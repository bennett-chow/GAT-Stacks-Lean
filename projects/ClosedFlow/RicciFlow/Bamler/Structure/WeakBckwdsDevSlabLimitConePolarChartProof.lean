/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitSectorChartProof

/-! # (S-a) the cone polar chart of the slab limit: the split (J562)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7186–7199 (`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`, `M'∞` a flat 2-dimensional cone over a compact link of
length `2π e^{W∞}`, possibly minus its vertex), through `Thm_limit_from_almost_cone`
(Theorem 15.80, lines 5742–5830, at `k = n - 2`), which precedes `Lem_weak_bckwds_pseudo`.

J551's (S-a) `WeakBckwdsDevSlabLimitConePolarChartStatement` is closed here
(`weakBckwdsDevSlabLimitConePolarChart_of_children`) over three children, stated at the level
of the slab `𝔽`-limit slice (not of the ball of a point `q`), so that (b-1)
`WeakBckwdsDevSlabFarLimitRegularBallStatement` can consume them as well.

* **Vocabulary.** `conePolarDist θ` is the distance of `C(S¹_θ) × ℝᵏ` in polar coordinates
  `(r, φ, w)`; `SliceConeProductOn s θ c hs Φ Ψ` says that `Ψ` maps `{r ≥ 0}` onto the slice
  `𝒳_s`, distance-preservingly for `conePolarDist θ`, and agrees on `{r > 0}` with
  `c(Φ ·, s)` for a flat cone polar chart `Φ` (`ConePolarChartOn`) of a regular chart `c`.
* **(S-a2) Bamler III obligation** `WeakBckwdsDevSlabLimitSliceConeProductStatement`: every
  slice `s ∈ [-131, -1]` of a slab `𝔽`-limit carries such a structure, with
  `2π e^{-Y} ≤ θ ≤ 2π`.
* **(S-a3) metric-geometry obligation** `SliceConeAxisSingularStatement`: for any metric flow,
  a slice carrying such a structure with `0 < θ < 2π` has singular axis points.
* **(S-a3′) proved**: the axis foot `(0, φ, w)` of `(r, φ, w)` is at distance `r`
  (`conePolarDist_axis_foot`), and every axis point is at distance `≥ r`
  (`le_conePolarDist_axis`).
* **(S-a4) Bamler III obligation** `WeakBckwdsDevSlabLimitFlatRecentreStatement`: the case
  `θ = 2π`: a point whose slice ball `B(q, Λ)` is regular has cone radius `≥ Λ` in some
  `2π`-structure (recentre the polar coordinates when the axis is regular).

Glue (proved): (S-a2) at `s = q.time` gives `θ`, `c`, `Φ`, `Ψ`. If `θ < 2π`, write
`q = Ψ p₀`; the axis foot `Ψ (0, φ₀, w₀)` is singular (S-a3) and at distance `p₀.1` (S-a3′), so
`B(q, Λ) ⊆ ℛ` forces `Λ ≤ p₀.1`, hence `p₀.1 > 0` and `q = c(Φ p₀, s)`. If `θ = 2π`, (S-a4)
gives the structure and `p₀` directly.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-S/P/R/W), (K′), (D), (D-K),
(K1), (K1-a), (SC) or (FX) is used; no `hessTensorAt`, no `NashRow*` input, no spine box.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Vocabulary -/

/-- **The angular separation in `S¹_θ = ℝ / θℤ`**: `inf_{m ∈ ℤ} |φ - φ' + mθ|`. -/
def coneAngleSep (θ φ φ' : ℝ) : ℝ :=
  ⨅ m : ℤ, |φ - φ' + (m : ℝ) * θ|

/-- **The distance of `C(S¹_θ) × ℝᵏ` in polar coordinates.** For `p = (r, φ, w)` and
`p' = (r', φ', w')` with `r, r' ≥ 0` and angular separation `δ` in `S¹_θ`:
`√(r² + r'² - 2 r r' cos (min δ π) + |w - w'|²)` (the flat cone law of cosines, `r + r'` once
`δ ≥ π`, in metric product with `ℝᵏ`). -/
def conePolarDist (θ : ℝ) {k : ℕ} (p p' : ℝ × ℝ × EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p'.1 ^ 2 -
    2 * p.1 * p'.1 * Real.cos (min (coneAngleSep θ p.2.1 p'.2.1) Real.pi) +
      ‖p.2.2 - p'.2.2‖ ^ 2)

/-- **The slice `𝒳_s` is the flat cone product `C(S¹_θ) × ℝᵏ`, read in a regular chart.**
`Φ` is a flat cone polar chart of the regular chart `c` at time `s` (`ConePolarChartOn`);
`Ψ` maps the polar half-space `{r ≥ 0}` onto the slice `𝒳_s`, with
`d_s(Ψ p, Ψ p') = conePolarDist θ p p'`; off the axis (`r > 0`) `Ψ p = c(Φ p, s)`. The axis
points `Ψ (0, φ, w)` (`φ` irrelevant) need not lie in the chart. -/
def SliceConeProductOn {I : Set ℝ} {F : MetricFlow.{u} I} {k : ℕ} (s : I) (θ : ℝ)
    (c : F.RegularChart) (hs : (s : ℝ) ∈ c.times)
    (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin k) → c.Carrier)
    (Ψ : ℝ × ℝ × EuclideanSpace ℝ (Fin k) → F.Slice s) : Prop :=
  ConePolarChartOn c Φ θ s ∧
    (∀ p : ℝ × ℝ × EuclideanSpace ℝ (Fin k), 0 < p.1 →
      c.toSpaceTime (Φ p, ⟨(s : ℝ), hs⟩) = ⟨s, Ψ p⟩) ∧
    (∀ x : F.Slice s, ∃ p : ℝ × ℝ × EuclideanSpace ℝ (Fin k), 0 ≤ p.1 ∧ Ψ p = x) ∧
    ∀ p p' : ℝ × ℝ × EuclideanSpace ℝ (Fin k), 0 ≤ p.1 → 0 ≤ p'.1 →
      dist (Ψ p) (Ψ p') = conePolarDist θ p p'

/-! ## (S-a3′) proved: the axis foot -/

/-- **(S-a3′) The axis foot is at distance `r`.** `conePolarDist θ (r, φ, w) (0, φ, w) = r` for
`r ≥ 0`. -/
theorem conePolarDist_axis_foot (θ : ℝ) {k : ℕ} {p : ℝ × ℝ × EuclideanSpace ℝ (Fin k)}
    (hp : 0 ≤ p.1) : conePolarDist θ p (0, p.2.1, p.2.2) = p.1 := by
  unfold conePolarDist
  simp only [sub_self, norm_zero]
  rw [show p.1 ^ 2 + (0 : ℝ) ^ 2 - 2 * p.1 * 0 *
      Real.cos (min (coneAngleSep θ p.2.1 p.2.1) Real.pi) + (0 : ℝ) ^ 2 = p.1 ^ 2 by ring]
  exact Real.sqrt_sq hp

/-- **(S-a3′) Every axis point is at distance `≥ r`.**
`r ≤ conePolarDist θ (r, φ, w) (0, φ', w')` for `r ≥ 0`. -/
theorem le_conePolarDist_axis (θ : ℝ) {k : ℕ} {p : ℝ × ℝ × EuclideanSpace ℝ (Fin k)}
    (hp : 0 ≤ p.1) (φ' : ℝ) (w' : EuclideanSpace ℝ (Fin k)) :
    p.1 ≤ conePolarDist θ p (0, φ', w') := by
  unfold conePolarDist
  rw [show p.1 ^ 2 + (0 : ℝ) ^ 2 - 2 * p.1 * 0 *
      Real.cos (min (coneAngleSep θ p.2.1 φ') Real.pi) + ‖p.2.2 - w'‖ ^ 2 =
      p.1 ^ 2 + ‖p.2.2 - w'‖ ^ 2 by ring]
  calc p.1 = Real.sqrt (p.1 ^ 2) := (Real.sqrt_sq hp).symm
    _ ≤ Real.sqrt (p.1 ^ 2 + ‖p.2.2 - w'‖ ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-! ## (S-a2) Bamler III obligation: the slice is the flat cone product -/

variable (E) in
/-- **(S-a2) Bamler III obligation: each slice `s ∈ [-131, -1]` of a slab `𝔽`-limit is the flat
cone product `C(S¹_θ) × ℝⁿ⁻²` with `2π e^{-Y} ≤ θ ≤ 2π`** (Bamler III, `Lem_weak_bckwds_pseudo`,
lines 7186–7199, through `Thm_limit_from_almost_cone`, lines 5742–5830, at `k = n - 2`).
Hypotheses of (B3-b) on the rows; for every `𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows and every
`s ∈ [-131, -1]` there are `θ`, a regular chart `c` through time `s`, a flat cone polar chart
`Φ` of `c` and `Ψ` with `SliceConeProductOn s θ c hs Φ Ψ`.

*Why true.* Lines 7186–7199: `ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋` with `M'∞` the flat cone over a compact
1-dimensional link of length `θ = 2π e^{W∞}`, possibly minus its vertex; `W∞ = lim Wᵢ ≥ -Y`
(row entropy bound) and `W∞ ≤ 0`, so `2π e^{-Y} ≤ θ ≤ 2π`. The link is one circle: by Bamler I
Cor 5.11 far points on a component of length `θ₁` have `𝒩(τ) → log (θ₁/2π)`, which must equal
`W∞`. The limit is static on `(-∞, 0)` (J117 almost static rows), so `ℛ_{<0} = ℛ_s × (-∞, 0)`
is one regular chart `c`, with `c.metric s` the flat cone product metric off the axis; `Φ` is
its polar parametrisation (arclength `φ`). `𝒳_s` is the metric completion of `ℛ_s` (`𝒳`
`H_n`-concentrated, future continuous with full support, `ν(𝒮_s) = 0`), i.e. the metric product
`C(S¹_θ) × ℝⁿ⁻²`; `Ψ` is the completed polar parametrisation. Size: 250–400. Split next:
(S-a2-i) static product chart `ℛ_{<0} = ℛ_s × (-∞, 0)` (overlaps (a-2)
`WeakBckwdsDevSlabLimitWorldlineChartStatement`); (S-a2-ii) Thm 15.80 read in the `𝔽`-limit
(cone product, link one circle, `θ` bounds); (S-a2-iii) `𝒳_s` is the completion of `ℛ_s`.

*Refute note.* Flat tori of growing size: `𝒳_s = ℝⁿ`, `θ = 2π`, `Ψ` polar coordinates about any
axis, `c` the identity chart minus that axis. Smoothed cone rows of angle `θ < 2π`: `𝒳_s` the
cone product, axis singular. Not vacuous: `θ`, `c`, `Φ`, `Ψ` are produced. -/
def WeakBckwdsDevSlabLimitSliceConeProductStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ s : Rl.times, (s : ℝ) ∈ Icc (-131 : ℝ) (-1) →
    ∃ (θ : ℝ) (c : Rl.flow.RegularChart) (hs : (s : ℝ) ∈ c.times)
      (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → c.Carrier)
      (Ψ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → Rl.flow.Slice s),
      2 * Real.pi * Real.exp (-Y) ≤ θ ∧ θ ≤ 2 * Real.pi ∧ SliceConeProductOn s θ c hs Φ Ψ

/-! ## (S-a3) metric-geometry obligation: the axis of a cone of angle `< 2π` is singular -/

/-- **(S-a3) metric-geometry obligation: axis points of a cone-product slice of angle
`0 < θ < 2π` are singular** (Bamler III, lines 7186–7199, "possibly minus its vertex"; journal
Definition 9.13 of regular points). For any metric flow `F`, a slice `𝒳_s` with
`SliceConeProductOn s θ c hs Φ Ψ` and `0 < θ < 2π` has `(s, Ψ (0, φ, w)) ∉ ℛ`.

*Why true.* If `x₀ = Ψ (0, φ, w)` were regular, a regular chart `c'` through `(s, x₀)` would
make a small slice ball `B(x₀, ρ)` isometric (condition (3), local isometry; the chart is open
in space-time, so its slice contains a slice ball) to a ball of a smooth Riemannian manifold
`(M', g'_s)`, whose metric tangent cone at every point is `ℝ^{dim M'}`. Through `Ψ` the same
ball is isometric to a ball about an axis point of `C(S¹_θ) × ℝᵏ`, whose tangent cone there is
`C(S¹_θ) × ℝᵏ` itself; Hausdorff dimension forces `dim M' = k + 2`, and `C(S¹_θ) × ℝᵏ` is not
isometric to `ℝ^{k+2}` for `θ < 2π` (the unit ball has `θ/2π` times the Euclidean volume).
No Bamler input. Size: 150–250 (tangent cones of a Riemannian ball; volume ratio of the cone).

*Refute note.* `θ = 2π`: the axis of `ℝ² × ℝᵏ` is regular, so `θ < 2π` is needed. -/
def SliceConeAxisSingularStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (k : ℕ) (s : I) (θ : ℝ) (c : F.RegularChart)
    (hs : (s : ℝ) ∈ c.times) (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin k) → c.Carrier)
    (Ψ : ℝ × ℝ × EuclideanSpace ℝ (Fin k) → F.Slice s),
    SliceConeProductOn s θ c hs Φ Ψ → 0 < θ → θ < 2 * Real.pi →
    ∀ (φ : ℝ) (w : EuclideanSpace ℝ (Fin k)), (⟨s, Ψ (0, φ, w)⟩ : F.SpaceTime) ∉ F.regularPart

/-! ## (S-a4) Bamler III obligation: the flat case `θ = 2π` -/

variable (E) in
/-- **(S-a4) Bamler III obligation: in the flat case `θ = 2π` the polar coordinates can be
recentred away from a regular ball** (Bamler III, lines 7186–7199). Hypotheses of (S-a2). If a
slice `s ∈ [-131, -1]` of a slab `𝔽`-limit carries a structure `SliceConeProductOn s (2π) …` and
the slice ball `B(q, Λ)` (`Λ > 0`) is regular, then some structure
`SliceConeProductOn s (2π) c' hs' Φ' Ψ'` has `q = Ψ' p₀` with `Λ ≤ p₀.1`.

*Why true.* If the axis foot `Ψ (0, φ₀, w₀)` of `x = Ψ p₀` is singular, it is at distance
`p₀.1` from `x` (`conePolarDist_axis_foot`), so `B(x, Λ) ⊆ ℛ` forces `p₀.1 ≥ Λ` and the given
structure works. Otherwise: `θ = 2π` means `W∞ = 0`, so the slice `𝒳_s = ℝⁿ` is regular
(Bamler III ε-regularity at Nash entropy `0`), the static regular part
`ℛ_{<0} = ℝⁿ × (-∞, 0)` is one regular chart (as in (S-a2-i)), and its restriction to the
complement of an axis `{o'} × ℝⁿ⁻²`, `o'` at planar distance `Λ` from `x`, read in polar
coordinates about that axis, is the required structure. Size: 120–200 (on top of (S-a2-i)).

*Refute note.* Flat tori: `𝒳_s = ℝⁿ`, the axis may be put anywhere; the bound `Λ ≤ p₀.1` is
achieved by choosing `o'` at distance `Λ`. -/
def WeakBckwdsDevSlabLimitFlatRecentreStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ s : Rl.times, (s : ℝ) ∈ Icc (-131 : ℝ) (-1) →
  ∀ (c : Rl.flow.RegularChart) (hs : (s : ℝ) ∈ c.times)
    (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → c.Carrier)
    (Ψ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → Rl.flow.Slice s),
    SliceConeProductOn s (2 * Real.pi) c hs Φ Ψ →
  ∀ (x : Rl.flow.Slice s) (Λ : ℝ), 0 < Λ →
    (∀ z : Rl.flow.Slice s, dist x z < Λ → (⟨s, z⟩ : Rl.flow.SpaceTime) ∈ Rl.flow.regularPart) →
    ∃ (c' : Rl.flow.RegularChart) (hs' : (s : ℝ) ∈ c'.times)
      (Φ' : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → c'.Carrier)
      (Ψ' : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → Rl.flow.Slice s)
      (p₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))),
      SliceConeProductOn s (2 * Real.pi) c' hs' Φ' Ψ' ∧ Λ ≤ p₀.1 ∧ Ψ' p₀ = x

/-! ## The glue -/

/-- **(S-a) over (S-a2), (S-a3) and (S-a4).** (S-a2) at `s = q.time` gives `θ`, `c`, `Φ`, `Ψ`.
If `θ < 2π`: `q = Ψ p₀`, the axis foot `Ψ (0, φ₀, w₀)` is singular (S-a3) at distance `p₀.1`
(S-a3′), so `Λ ≤ p₀.1`. If `θ = 2π`: (S-a4). In both cases `p₀.1 ≥ Λ > 0`, so
`c(Φ p₀, s) = (s, Ψ p₀) = q`. -/
theorem weakBckwdsDevSlabLimitConePolarChart_of_children
    (h2 : WeakBckwdsDevSlabLimitSliceConeProductStatement.{u} E)
    (h3 : SliceConeAxisSingularStatement.{u})
    (h4 : WeakBckwdsDevSlabLimitFlatRecentreStatement.{u} E) :
    WeakBckwdsDevSlabLimitConePolarChartStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim slim q hsl hqt Λ hΛ
    hreg
  subst hqt
  obtain ⟨θ, c, hs, Φ, Ψ, hθ, hθ2, hcone⟩ :=
    h2 n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim q.time hsl
  -- the conclusion from any structure and a point `p₀` of radius `≥ Λ` over `q`
  have finish : ∀ (θ' : ℝ) (c' : Rl.flow.RegularChart) (hs' : (q.time : ℝ) ∈ c'.times)
      (Φ' : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → c'.Carrier)
      (Ψ' : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → Rl.flow.Slice q.time)
      (p₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))),
      SliceConeProductOn q.time θ' c' hs' Φ' Ψ' → 2 * Real.pi * Real.exp (-Y) ≤ θ' →
      Λ ≤ p₀.1 → Ψ' p₀ = q.point →
      ∃ (θ : ℝ) (c : Rl.flow.RegularChart) (hslim : (q.time : ℝ) ∈ c.times)
        (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → c.Carrier)
        (p₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))),
        2 * Real.pi * Real.exp (-Y) ≤ θ ∧ ConePolarChartOn c Φ θ (q.time : ℝ) ∧ Λ ≤ p₀.1 ∧
        c.toSpaceTime (Φ p₀, ⟨(q.time : ℝ), hslim⟩) = q := by
    intro θ' c' hs' Φ' Ψ' p₀ hc' hθ' hp₀ hq₀
    refine ⟨θ', c', hs', Φ', p₀, hθ', hc'.1, hp₀, ?_⟩
    rw [hc'.2.1 p₀ (hΛ.trans_le hp₀), hq₀]
  rcases hθ2.lt_or_eq with hlt | heq
  · obtain ⟨p₀, hp₀, hq₀⟩ := hcone.2.2.1 q.point
    have hθpos : 0 < θ :=
      lt_of_lt_of_le (by have := Real.exp_pos (-Y); positivity) hθ
    have hsing := h3 Rl.flow _ q.time θ c hs Φ Ψ hcone hθpos hlt p₀.2.1 p₀.2.2
    have hdist : dist q.point (Ψ (0, p₀.2.1, p₀.2.2)) = p₀.1 := by
      rw [← hq₀, hcone.2.2.2 _ _ hp₀ le_rfl]
      exact conePolarDist_axis_foot θ hp₀
    refine finish θ c hs Φ Ψ p₀ hcone hθ ?_ hq₀
    by_contra hlt'
    exact hsing (hreg _ (hdist.trans_lt (not_le.mp hlt')))
  · subst heq
    obtain ⟨c', hs', Φ', Ψ', p₀, hc', hp₀, hq₀⟩ :=
      h4 n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim q.time hsl c hs Φ Ψ
        hcone q.point Λ hΛ hreg
    exact finish _ c' hs' Φ' Ψ' p₀ hc' hθ hp₀ hq₀

end RicciFlow.Bamler.Structure
