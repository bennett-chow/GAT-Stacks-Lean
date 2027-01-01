/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevAlongRadialEquicontProof
import RicciFlow.Bamler.Structure.CentredLimitSpaceTimeChartFamilyChildren

/-! # Child (E-y), the squared splitting maps along the glued maps, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5748 (`eq_def_q_i_codim_2`),
l.7186–7199, and `Lem_splitting_map_HE_control_beyond` (l.6454); Bamler II, arXiv v2
`synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31).

`weakBckwdsDevAlongSplitSqEquicont_of_grad` proves the frozen
`WeakBckwdsDevAlongSplitSqEquicontStatement` (`WeakBckwdsDevAlongRadialEquicontProof.lean`) over
two open children:

* (E-y-i) `WeakBckwdsDevSplitSupStatement` (**open**, row specific): the `C⁰` bound of each
  splitting component `yⱼ` read along `Dg.map m` on compacta of `ℛ*`;
* (E-y-ii-a) `LimitRowHeatChartGradStatement` (**open**, generic in the rows and the window
  `a`): heat solutions of the rows, smooth on the window and eventually bounded on compacta of
  `ℛ*` along the glued maps, have eventually bounded differentials in the moving charts
  `(x₁, s) ↦ uₘ(Tₘ + s, Dg.map m (c(ch⁻¹ x₁, s)))` on compacta.

Proved here:

* `weakBckwdsDevAlongSplitSqEquicont_of_children`: (E-y) from (E-y-i) and the intermediate
  generic child (E-y-ii) `LimitRowHeatReadEquicontStatement` (equicontinuity of such heat
  solutions along the glued maps): the heat equation and smoothness of `yⱼ` on `[Tₘ - 3, Tₘ]`
  eventually (`WeakBckwdsRowHyps.{heat, smooth}`, `Dₘ → ∞`), and `|Σ aⱼ² - Σ bⱼ²| ≤
  k e (1 + 2B)` for `|aⱼ - bⱼ| < e ≤ 1`, `|bⱼ| ≤ B` (`abs_sum_sq_sub_sum_sq_le`);
* `limitRowHeatReadEquicont_of_grad`: (E-y-ii) from (E-y-ii-a), by the mean value inequality on
  a closed ball in a chart of a regular chart through `y₀`, whose image is open;
* `weakBckwdsDevCaptureHitBand_of_splitSupGrad`: the band child of 3A over the two children.

No `Thm214Nash`, `hBoot`, `Box210` nullity, all-`φ` or all-`Δ` hypothesis is a binder of any
statement here; neither `ℛ = ℛ*`, `SurvivalFloorExit`, the static-limit times clause, an endpoint
radius floor nor worldline persistence is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## A real estimate -/

/-- **Squared norms of close vectors are close.** If `|aⱼ - bⱼ| < e ≤ 1` and `|bⱼ| ≤ B` for
`j < k`, then `|Σ aⱼ² - Σ bⱼ²| ≤ k e (1 + 2B)`. -/
theorem abs_sum_sq_sub_sum_sq_le {k : ℕ} (a b : Fin k → ℝ) {B e : ℝ}
    (hb : ∀ j, |b j| ≤ B) (hab : ∀ j, |a j - b j| < e) (he : e ≤ 1) :
    |∑ j, a j ^ 2 - ∑ j, b j ^ 2| ≤ k * (e * (1 + 2 * B)) := by
  have hterm : ∀ j, |a j ^ 2 - b j ^ 2| ≤ e * (1 + 2 * B) := by
    intro j
    have e1 : a j ^ 2 - b j ^ 2 = (a j - b j) * ((a j - b j) + 2 * b j) := by ring
    have h1 : |(a j - b j) + 2 * b j| ≤ 1 + 2 * B := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hab j, hb j]
    rw [e1, abs_mul]
    exact mul_le_mul (hab j).le h1 (abs_nonneg _) ((abs_nonneg _).trans (hab j).le)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  simp

/-! ## The children -/

variable (E) in
/-- **Child (E-y-i): the `C⁰` bound of the splitting maps on compacta of `ℛ*`** (Bamler III,
`Lem_splitting_map_HE_control_beyond`, l.6454, as used at l.7129 and l.7186–7199). In the
setting of `WeakBckwdsDevAlongSplitSqEquicontStatement`, on every compact `S ⊆ ℛ*` each component
`yⱼ` of the row splitting map, at the row time `Tₘ + t(x)` and read along `Dg.map m`, is
eventually bounded uniformly in `m`.

*Why true.* The splitting maps solve the heat equation on `[Tₘ - Dₘ, Tₘ]`, `Dₘ → ∞`, have mean
`0` against `ν_{p,T;s}` (`IsStrongSplittingMap.mean`) and gradient Gram error `≤ εₘ`
(`gram`), so `∫ yⱼ² dν_s ≤ C |s - T|` (Poincaré, Bamler I Thm 1.10). The points
`(Dg.map m x, Tₘ + t(x))`, `x ∈ S`, converge within `C` to `x` (`Dg.point_tendsto`), so they lie
eventually in one `P*(pₘ, Tₘ; Λ)`; HE control (`Lem_splitting_map_HE_control_beyond`, with
`-Y ≤ 𝒩`) gives `|yⱼ| ≤ C(Y) (1 + Λ)` there. Alternatively: on `S` the curvature radius and the
kernel density are bounded below (`radius_lower`, `density_lower`), so the weighted `L²` bound is
an `L²` bound on parabolic cylinders of fixed size, and the mean value inequality for the
subsolution `yⱼ²` gives the bound. The Lane A analogue `CentredChartFamilyCoordSupStatement`
(proved over `CentredPastRows`, dimension `4`) cannot be bound here.

*Refute notes.* (1) The constant `Cb` may depend on `S` and `j`, not on `m` or `x`. (2) Without
`mean` the statement fails (`yⱼ + cₘ`, `cₘ → ∞`, is still a strong splitting map up to the
mean), but `mean` is a field of `h.split`. (3) Before `S ⊆ Dg.domain m` the value `Dg.map m x`
is arbitrary, but `yⱼ` is a real function on the whole closed row, and HE control is a bound on
all of `P*`, which contains those points eventually. (4) Static flat rows `ℝ² × T^{n-2}` of
growing size with identity maps: `yⱼ` are coordinates, bounded on compacta. -/
def WeakBckwdsDevSplitSupStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible
        (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3)))
      (Dg : LimitRowSpacetimeMapsAlong'' (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn
        hcompat id),
    ∀ (j : Fin (n - 2)) (S : Set R.flow.SpaceTime), IsCompact S →
    S ⊆ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat →
    ∃ Cb : ℝ, ∀ᶠ m in atTop, ∀ x ∈ S,
      |y (L.subsequence (ξ (φ m))) j
        ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ)) (Dg.map m x)| ≤ Cb

variable (E) in
/-- **Child (E-y-ii), generic: heat solutions bounded on compacta of `ℛ*` are equicontinuous
along the glued maps** (Bamler II Theorem 9.31(a), (c); the "standard local derivative
estimates" of Bamler III l.7129). For limit rows `Z`, an `𝔽`-limit `(φ, R, C)`, the window
`a < 0` and glued maps `Dg` of Theorem 9.31 along the whole sequence: if `uₘ` is eventually
jointly smooth on `[Tₘ + a, Tₘ] × M` and solves the heat equation `∂ₜ u = Δ_{g(t)} u` there,
and on every compact `S ⊆ ℛ*` the reads `uₘ(Tₘ + t(x), Dg.map m x)` are eventually bounded
uniformly in `m`, then at every `y₀ ∈ ℛ*` and for every `δ > 0` there is a neighbourhood `O` of
`y₀` such that eventually `|uₘ(Tₘ + t(y₁), Dg.map m y₁) - uₘ(Tₘ + t(y₀), Dg.map m y₀)| < δ` on
`O ∩ ℛ*`.

*Why true (route, as Lane A's chart family on the window `(-1, 0)`).* Take a regular chart `c`
around `y₀` with a compact chart box inside `ℛ*` (`exists_compact_box_limitRowStar`) and a
chart `ch` of `c.Carrier`. In `(x₁, s) ↦ uₘ(Tₘ + s, Dg.map m (c(ch⁻¹ x₁, s)))` the heat
equation is a drift parabolic equation with `A = G⁻¹`, `b = -G^{ab} Γ^k_ab + G^{km} τ_m`
(as `CentredChartCoordHeatDriftStatement`, `cchd_core`), whose coefficients are eventually
bounded in every `C^r` and uniformly elliptic on compacta (`Dg.joint_metric`, `Dg.time_vector`;
as `CentredChartCoord{CoeffBound, Elliptic}Statement`, stated there for `a = -1`). With the
`C⁰` bound, `driftParabolicJetFromSup` (proved) bounds the first jets uniformly on a compact
convex neighbourhood of the chart point of `y₀`, so the reads are equi-Lipschitz there, and the
chart image of a small ball is the neighbourhood `O` (the chart is an open embedding).

*Shared use.* The jet bound inside this route (every order `r`, on compacta of `ℛ*`) is the
limit-level interior estimate; the row-level drift child `WeakBckwdsDevRowRadialDriftStatement`
needs instead a row-level interior estimate on parabolic balls with a curvature-radius floor.

*Refute notes.* (1) Not vacuous: static flat rows, identity maps, `u` a linear coordinate.
(2) The heat equation is one-sided at `Tₘ + a` and `Tₘ`, but points of `ℛ*` have times in
`(a, 0)`, so only interior times enter. (3) Without the `C⁰` hypothesis it fails
(`uₘ = m`, constant, is a heat solution, but its differences are `0`; `uₘ = m · ℓ` for a
linear coordinate `ℓ` of flat rows is a heat solution that is not equicontinuous); with it,
interior estimates apply. (4) Junk: `Dg.map m y₁` is arbitrary before `y₁ ∈ U_m`, but `O` may
be taken inside a compact subset of `ℛ*`, which is eventually in `U_m` (`Dg.exhausts`). -/
def LimitRowHeatReadEquicontStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ), a < 0 →
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
      (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat id)
      (u : ∀ m, ℝ → (Z (φ m)).M → ℝ),
    (∀ᶠ m in atTop, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (u m))
      (Icc ((Z (φ m)).T + a) (Z (φ m)).T ×ˢ univ)) →
    (∀ᶠ m in atTop, ∀ s ∈ Icc ((Z (φ m)).T + a) (Z (φ m)).T, ∀ x,
      HasDerivWithinAt (fun s => u m s x) (sliceLaplacian (Z (φ m)).S.base.metric s (u m s) x)
        (Icc ((Z (φ m)).T + a) (Z (φ m)).T) s) →
    (∀ S : Set R.flow.SpaceTime, IsCompact S → S ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
      ∃ Cb : ℝ, ∀ᶠ m in atTop, ∀ x ∈ S,
        |u m ((Z (φ m)).T + (x.time : ℝ)) (Dg.map m x)| ≤ Cb) →
    ∀ y₀ ∈ limitRowStar Z φ R C M a hI hIn hcompat, ∀ δ : ℝ, 0 < δ →
      ∃ O ∈ 𝓝 y₀, ∀ᶠ m in atTop, ∀ y₁ ∈ O, y₁ ∈ limitRowStar Z φ R C M a hI hIn hcompat →
        |u m ((Z (φ m)).T + (y₁.time : ℝ)) (Dg.map m y₁) -
          u m ((Z (φ m)).T + (y₀.time : ℝ)) (Dg.map m y₀)| < δ

/-! ## The assembly -/

/-- **Child (E-y) over (E-y-i) and (E-y-ii).** For each component `j`, (E-y-ii) with
`uₘ = yⱼ` (heat equation and smoothness on `[Tₘ - 3, Tₘ]` once `Dₘ ≥ 3`, from
`WeakBckwdsRowHyps.{heat, smooth}`, and the `C⁰` bound (E-y-i)) gives `Oⱼ` for the tolerance
`e = min 1 (δ / (2 (k + 1) (1 + 2B)))`, where `B` bounds the components at `y₀` ((E-y-i) on
`{y₀}`); on `⋂ⱼ Oⱼ` the squared norms differ by at most `k e (1 + 2B) < δ`. -/
theorem weakBckwdsDevAlongSplitSqEquicont_of_children
    (hsup : WeakBckwdsDevSplitSupStatement.{u} E)
    (hequi : LimitRowHeatReadEquicontStatement.{u} E) :
    WeakBckwdsDevAlongSplitSqEquicontStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t ht L ξ hξ hD φ R C hZ M hlt hS hI hIn hcompat Dg y₀ hy₀
    ht₀ δ hδ
  have hh := h.comp (L.strictMono.comp hξ).tendsto_atTop
  have hlim := hh.limitRow_tolerance_tendsto hD
  -- eventually the windows exceed `3`
  have hD3 : ∀ᶠ m in atTop, 3 ≤ D (L.subsequence (ξ (φ m))) :=
    (hh.window_tendsto.comp hZ.1.tendsto_atTop).eventually_ge_atTop 3
  -- the bound of the components at `y₀`
  have hB : ∀ j, ∃ Cb : ℝ, ∀ᶠ m in atTop,
      |y (L.subsequence (ξ (φ m))) j
        ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (y₀.time : ℝ)) (Dg.map m y₀)| ≤ Cb :=
    fun j => by
      obtain ⟨Cb, hCb⟩ := hsup n hn hn2 Y X D ε y U ψ h t ht L ξ hξ hD φ R C hZ M hlt hS hI hIn
        hcompat Dg j {y₀} isCompact_singleton (singleton_subset_iff.2 hy₀)
      exact ⟨Cb, hCb.mono fun m hm => hm y₀ rfl⟩
  choose Cb hCb using hB
  set B : ℝ := ∑ j, |Cb j| with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hCbB : ∀ j, Cb j ≤ B := fun j =>
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (Cb i))
      (Finset.mem_univ j))
  obtain ⟨kr, hkr⟩ : ∃ kr : ℝ, kr = ((n - 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hden : 0 < 2 * (kr + 1) * (1 + 2 * B) := by
    have : (0 : ℝ) ≤ kr := hkr ▸ Nat.cast_nonneg _
    positivity
  set e : ℝ := min 1 (δ / (2 * (kr + 1) * (1 + 2 * B))) with he
  have he0 : 0 < e := lt_min one_pos (div_pos hδ hden)
  have he1 : e ≤ 1 := min_le_left _ _
  have heδ : e * (2 * (kr + 1) * (1 + 2 * B)) ≤ δ := (le_div_iff₀ hden).1 (min_le_right _ _)
  -- equicontinuity of each component
  have hO : ∀ j : Fin (n - 2), ∃ O ∈ 𝓝 y₀, ∀ᶠ m in atTop, ∀ y₁ ∈ O,
      y₁ ∈ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat →
      |y (L.subsequence (ξ (φ m))) j
          ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (y₁.time : ℝ)) (Dg.map m y₁) -
        y (L.subsequence (ξ (φ m))) j
          ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (y₀.time : ℝ)) (Dg.map m y₀)| < e := by
    intro j
    refine hequi Y (weakBckwdsDevSlabRows h L hξ hD) hlim φ R C hZ (-3) M (by norm_num) hlt hS
      hI hIn hcompat Dg (fun m => y (L.subsequence (ξ (φ m))) j) ?_ ?_ ?_ y₀ hy₀ e he0
    · filter_upwards [hD3] with m hm
      refine (hh.smooth (φ m) j).mono (prod_mono (Icc_subset_Icc ?_ le_rfl) subset_rfl)
      change (X (L.subsequence (ξ (φ m)))).time - D (L.subsequence (ξ (φ m))) ≤
        (X (L.subsequence (ξ (φ m)))).time + -3
      linarith
    · filter_upwards [hD3] with m hm s hs x
      have hsub : Icc ((X (L.subsequence (ξ (φ m)))).time + -3)
          (X (L.subsequence (ξ (φ m)))).time ⊆
          Icc ((X (L.subsequence (ξ (φ m)))).time - D (L.subsequence (ξ (φ m))))
            (X (L.subsequence (ξ (φ m)))).time := Icc_subset_Icc (by linarith) le_rfl
      exact (hh.heat (φ m) j s (hsub hs) x).mono hsub
    · intro S hSc hSs
      exact hsup n hn hn2 Y X D ε y U ψ h t ht L ξ hξ hD φ R C hZ M hlt hS hI hIn hcompat Dg j
        S hSc hSs
  choose O hOn hOev using hO
  refine ⟨⋂ j, O j, iInter_mem.2 hOn, ?_⟩
  filter_upwards [eventually_all.2 hOev, eventually_all.2 hCb] with m hm hbm y₁ hy₁ hy₁S
  have hest := abs_sum_sq_sub_sum_sq_le
    (fun j => y (L.subsequence (ξ (φ m))) j
      ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (y₁.time : ℝ)) (Dg.map m y₁))
    (fun j => y (L.subsequence (ξ (φ m))) j
      ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (y₀.time : ℝ)) (Dg.map m y₀))
    (B := B) (fun j => (hbm j).trans (hCbB j))
    (fun j => hm j y₁ (mem_iInter.1 hy₁ j) hy₁S) he1
  rw [← hkr] at hest
  refine lt_of_le_of_lt hest ?_
  have hk0 : (0 : ℝ) ≤ kr := hkr ▸ Nat.cast_nonneg _
  have h1 : kr * (e * (1 + 2 * B)) ≤ (kr + 1) * (e * (1 + 2 * B)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (kr + 1) * (e * (1 + 2 * B)) < e * (2 * (kr + 1) * (1 + 2 * B)) := by
    have : 0 < (kr + 1) * (e * (1 + 2 * B)) := by positivity
    nlinarith
  linarith

/-! ## Child (E-y-ii) over the chart gradient bound -/

variable (E) in
/-- **Child (E-y-ii-a), generic: the chart gradient bound for heat solutions** (Bamler II
Theorem 9.31; interior parabolic estimates, as Lane A's `CentredChartFamilyJetBoundStatement`
on the window `(-1, 0)`). In the setting of `LimitRowHeatReadEquicontStatement`, for a regular
chart `c` of `R`, a closed time window `[a', b'] ⊆ interior c.times ∩ (a, 0)`, a chart `ch` of
`c.Carrier` and a compact `K ⊆ ch.target × (a', b')`, the reads
`(x₁, s) ↦ uₘ(Tₘ + s, Dg.map m (c(ch⁻¹ x₁, s)))` are eventually differentiable on `K` with
differential bounded uniformly in `m`.

*Why true (route).* As Lane A's chain on the window `(-1, 0)`, with the window `a`: the chart
image of a compact neighbourhood of `K` lies in `ℛ*` (`mem_limitRowStar_of_regularStar`), hence
eventually in `U_m` (`Dg.exhausts`), where the read is smooth (`Dg.joint_smooth`, the joint
smoothness of `uₘ` at the interior times `Tₘ + s`). There the read solves the drift parabolic
equation of `cchd_core` (`A = G⁻¹`, `b = -G^{ab} Γ^k_ab + G^{km} τ_m`), whose coefficients are
eventually bounded in every `C^r` and uniformly elliptic (`Dg.joint_metric`, `Dg.time_vector`;
`CentredChartCoord{CoeffBound, Elliptic}Statement` are the `a = -1` cases), so with the `C⁰`
hypothesis `driftParabolicJetFromSup` (proved) bounds the first jet on `K`.

*Refute notes.* (1) Not vacuous: static flat rows, identity maps, `u` a linear coordinate.
(2) `K` is in the open window `(a', b')`, where `π s = s`, so the read is the genuine one.
(3) Without the `C⁰` hypothesis it fails (`uₘ = m ℓ`, `ℓ` linear on flat rows).
(4) Differentiability is claimed only eventually, once the chart image of `K` is in `U_m`. -/
def LimitRowHeatChartGradStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ), a < 0 →
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
      (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat id)
      (u : ∀ m, ℝ → (Z (φ m)).M → ℝ),
    (∀ᶠ m in atTop, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (u m))
      (Icc ((Z (φ m)).T + a) (Z (φ m)).T ×ˢ univ)) →
    (∀ᶠ m in atTop, ∀ s ∈ Icc ((Z (φ m)).T + a) (Z (φ m)).T, ∀ x,
      HasDerivWithinAt (fun s => u m s x) (sliceLaplacian (Z (φ m)).S.base.metric s (u m s) x)
        (Icc ((Z (φ m)).T + a) (Z (φ m)).T) s) →
    (∀ S : Set R.flow.SpaceTime, IsCompact S → S ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
      ∃ Cb : ℝ, ∀ᶠ m in atTop, ∀ x ∈ S,
        |u m ((Z (φ m)).T + (x.time : ℝ)) (Dg.map m x)| ≤ Cb) →
    ∀ (c : R.flow.RegularChart) (a' b' : ℝ) (hab : a' ≤ b') (hsub : Icc a' b' ⊆ interior c.times),
    Icc a' b' ⊆ Ioo a 0 →
    ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ K, IsCompact K → K ⊆ ch.target ×ˢ Ioo a' b' → ∃ Cb : ℝ, ∀ᶠ m in atTop, ∀ x ∈ K,
      DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        u m ((Z (φ m)).T + x.2) (Dg.map m (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x ∧
      ‖fderiv ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        u m ((Z (φ m)).T + x.2)
          (Dg.map m (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x‖ ≤ Cb

/-- **Child (E-y-ii) over the chart gradient bound (E-y-ii-a).** Take a regular chart `c`
through `y₀` at an interior time `s₀` (`exists_regularChart_interior`), a window
`[s₀ - η, s₀ + η] ⊆ interior c.times ∩ (a, 0)`, the chart `ch` at the chart point of `y₀` and a
closed ball `K` about `x₀ = (ch q₀, s₀)` in `ch.target × (s₀ - η, s₀ + η)`. By (E-y-ii-a) and
the mean value inequality on the convex `K`, the reads are `Cb`-Lipschitz on `K`; the
neighbourhood is the chart image of the points with `(ch q, s)` in a ball of radius
`r = min (ρ/2) (δ / (|Cb| + 1))` about `x₀` (open, as `c` is an open embedding). -/
theorem limitRowHeatReadEquicont_of_grad (hgrad : LimitRowHeatChartGradStatement.{u} E) :
    LimitRowHeatReadEquicontStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M ha hlt hS hI hIn hcompat Dg u hsm hheat hC0 y₀ hy₀ δ hδ
  obtain ⟨hsw, -⟩ := id hy₀
  have hkey : ∀ t : ℝ, t < 0 → R.times ∈ 𝓝 t := fun t ht => by
    rw [hZ.2.1]
    exact Iic_mem_nhds ht
  obtain ⟨c, q₀, hs, hint, hcp⟩ := MetricFlow.exists_regularChart_interior
    (Dg.star_subset_regular hy₀) (hkey _ hsw.2)
  -- the time window
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Ioo)
    (y₀.time : ℝ) ⟨hint, hsw⟩
  have hIcc : Icc ((y₀.time : ℝ) - ε / 2) ((y₀.time : ℝ) + ε / 2) ⊆
      interior c.times ∩ Ioo a 0 := fun τ hτ => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hτ.1, hτ.2])
  have hab : (y₀.time : ℝ) - ε / 2 ≤ (y₀.time : ℝ) + ε / 2 := by linarith
  have hsub : Icc ((y₀.time : ℝ) - ε / 2) ((y₀.time : ℝ) + ε / 2) ⊆ interior c.times :=
    fun τ hτ => (hIcc hτ).1
  have hwin : Icc ((y₀.time : ℝ) - ε / 2) ((y₀.time : ℝ) + ε / 2) ⊆ Ioo a 0 :=
    fun τ hτ => (hIcc hτ).2
  -- the chart and the compact ball
  set ch := chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀ with hchdef
  have hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ q₀
  set x₀ : EuclideanSpace ℝ (Fin c.dim) × ℝ := (ch q₀, (y₀.time : ℝ)) with hx₀
  have hx₀U : x₀ ∈ ch.target ×ˢ Ioo ((y₀.time : ℝ) - ε / 2) ((y₀.time : ℝ) + ε / 2) :=
    ⟨ch.map_source (mem_chart_source _ q₀), by constructor <;> linarith⟩
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 (ch.open_target.prod isOpen_Ioo) x₀ hx₀U
  have hKU : Metric.closedBall x₀ (ρ / 2) ⊆
      ch.target ×ˢ Ioo ((y₀.time : ℝ) - ε / 2) ((y₀.time : ℝ) + ε / 2) :=
    (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρU
  obtain ⟨Cb, hCb⟩ := hgrad Y Z hlim φ R C hZ a M ha hlt hS hI hIn hcompat Dg u hsm hheat hC0
    c _ _ hab hsub hwin ch hch (Metric.closedBall x₀ (ρ / 2)) (isCompact_closedBall _ _) hKU
  set r : ℝ := min (ρ / 2) (δ / (|Cb| + 1)) with hrdef
  have hr : 0 < r := lt_min (half_pos hρ) (div_pos hδ (by positivity))
  have hrK : Metric.ball x₀ r ⊆ Metric.closedBall x₀ (ρ / 2) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (min_le_left _ _))
  -- the neighbourhood
  set V : Set (c.Carrier × c.times) := (Prod.fst ⁻¹' ch.source) ∩
    (fun p : c.Carrier × c.times => (ch p.1, (p.2 : ℝ))) ⁻¹' Metric.ball x₀ r with hVdef
  have hVo : IsOpen V := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (ch.open_source.preimage continuous_fst)
      Metric.isOpen_ball
    exact (ch.continuousOn.comp continuous_fst.continuousOn fun p hp => hp).prodMk
      (continuous_subtype_val.comp continuous_snd).continuousOn
  have hp₀ : ((q₀, ⟨(y₀.time : ℝ), hs⟩) : c.Carrier × c.times) ∈ V :=
    ⟨mem_chart_source _ q₀, Metric.mem_ball_self hr⟩
  have hG : ∀ p ∈ V, stChartWindowPoint c hab hsub (ch.symm (ch p.1), (p.2 : ℝ)) =
      c.toSpaceTime p := by
    intro p hp
    have hτ : (p.2 : ℝ) ∈ Icc ((y₀.time : ℝ) - ε / 2) ((y₀.time : ℝ) + ε / 2) :=
      Ioo_subset_Icc_self (hKU (hrK hp.2)).2
    have htime : stChartWindowTime c hab hsub (p.2 : ℝ) = p.2 :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub hτ)
    change c.toSpaceTime (ch.symm (ch p.1), stChartWindowTime c hab hsub (p.2 : ℝ)) =
      c.toSpaceTime p
    rw [ch.left_inv hp.1, htime]
  refine ⟨c.toSpaceTime '' V, c.isOpenEmbedding_toSpaceTime.isOpenMap V hVo |>.mem_nhds
    ⟨_, hp₀, hcp⟩, ?_⟩
  filter_upwards [hCb] with m hm y₁ hy₁ _
  obtain ⟨p, hpV, rfl⟩ := hy₁
  set f : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ := fun x =>
    u m ((Z (φ m)).T + x.2) (Dg.map m (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))
    with hfdef
  have hxK : ((ch p.1, (p.2 : ℝ)) : EuclideanSpace ℝ (Fin c.dim) × ℝ) ∈
      Metric.closedBall x₀ (ρ / 2) := hrK hpV.2
  have hx₀K : x₀ ∈ Metric.closedBall x₀ (ρ / 2) := Metric.mem_closedBall_self (by positivity)
  have hmvt := (convex_closedBall x₀ (ρ / 2)).norm_image_sub_le_of_norm_fderiv_le
    (f := f) (fun x hx => (hm x hx).1) (fun x hx => (hm x hx).2) hx₀K hxK
  have e1 : f (ch p.1, (p.2 : ℝ)) =
      u m ((Z (φ m)).T + ((c.toSpaceTime p).time : ℝ)) (Dg.map m (c.toSpaceTime p)) := by
    simp only [hfdef, RegularChart.toSpaceTime_time]
    rw [hG p hpV]
  have e0 : f x₀ = u m ((Z (φ m)).T + (y₀.time : ℝ)) (Dg.map m y₀) := by
    have h0 := hG _ hp₀
    simp only [hfdef, hx₀]
    rw [h0, hcp]
  rw [← e1, ← e0, ← Real.norm_eq_abs]
  have hd : ‖((ch p.1, (p.2 : ℝ)) : EuclideanSpace ℝ (Fin c.dim) × ℝ) - x₀‖ < r := by
    rw [← dist_eq_norm]
    exact hpV.2
  have hr2 : r ≤ δ / (|Cb| + 1) := min_le_right _ _
  have hCr : |Cb| * r < δ := by
    have h1 : |Cb| * r ≤ |Cb| * (δ / (|Cb| + 1)) :=
      mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)
    have h2 : |Cb| * (δ / (|Cb| + 1)) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg Cb]
    linarith
  calc ‖f (ch p.1, (p.2 : ℝ)) - f x₀‖
      ≤ Cb * ‖((ch p.1, (p.2 : ℝ)) : EuclideanSpace ℝ (Fin c.dim) × ℝ) - x₀‖ := hmvt
    _ ≤ |Cb| * ‖((ch p.1, (p.2 : ℝ)) : EuclideanSpace ℝ (Fin c.dim) × ℝ) - x₀‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ ≤ |Cb| * r := mul_le_mul_of_nonneg_left hd.le (abs_nonneg _)
    _ < δ := hCr

/-- **Child (E-y) over (E-y-i) and the chart gradient bound (E-y-ii-a).** -/
theorem weakBckwdsDevAlongSplitSqEquicont_of_grad
    (hsup : WeakBckwdsDevSplitSupStatement.{u} E)
    (hgrad : LimitRowHeatChartGradStatement.{u} E) :
    WeakBckwdsDevAlongSplitSqEquicontStatement.{u} E :=
  weakBckwdsDevAlongSplitSqEquicont_of_children hsup (limitRowHeatReadEquicont_of_grad hgrad)

/-- **The band child over (E-y-i) and (E-y-ii-a).** -/
theorem weakBckwdsDevCaptureHitBand_of_splitSupGrad
    (hsup : WeakBckwdsDevSplitSupStatement.{u} E)
    (hgrad : LimitRowHeatChartGradStatement.{u} E) :
    WeakBckwdsDevCaptureHitBandStatement.{u} E :=
  weakBckwdsDevCaptureHitBand_of_splitSq (weakBckwdsDevAlongSplitSqEquicont_of_grad hsup hgrad)

end RicciFlow.Bamler.Structure
