/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitRegularBallFlatProof

/-! # (b-2-a) developed cone sectors in the slab limit: the split (J551)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7186–7199 (`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`, `M'∞` a flat 2-dimensional cone over a compact link of
length `θ = 2π e^{W∞}`, possibly minus its vertex), through `Thm_limit_from_almost_cone`
(Theorem 15.80, lines 5742–5830, at `k = n - 2`), which precedes `Lem_weak_bckwds_pseudo`.

J545's (b-2-a) `WeakBckwdsDevSlabLimitSectorChartStatement` is closed here
(`weakBckwdsDevSlabLimitSectorChart_of_children`) over two children.

**Can the proved cone theorems be fed?** No, not directly. `codimTwoConeSliceLimitGen` and the
`ConeLimit*` files produce *slice-level* smooth cone limits (`CodimTwoConeSliceGen`,
`SplitConeLimitGen`: charts from the cone model into the rows at one slice of age in `[1, 2]`).
The binder `L : SplitConeLimitGen n (n - 2) 1 X y t` already is such a limit. Neither object is
the `𝔽`-limit `Rl` of the slab rows, whose regular part at `s∞ ∈ [-131, -1]` the leaf is about.
The missing bridge is the identification of `ℛ_{s∞}` of the `𝔽`-limit with the cone product
(lines 7186–7199: Bamler II Thm 9.31 smooth convergence on `ℛ`, staticity of the limit, and the
singular set of the slice being the axis). That bridge is the child (S-a) below.

* **(S-a) Bamler III obligation** `WeakBckwdsDevSlabLimitConePolarChartStatement`: a point `q`
  of the slab limit at `s∞ ∈ [-131, -1]` with a regular slice ball `B(q, Λ)` lies in a polar
  chart `Φ(r, φ, y)` of the flat cone product `C(S¹_θ) × ℝⁿ⁻²`, `θ ≥ 2π e^{-Y}`, read in one
  regular chart `c`, at cone radius `r(q) ≥ Λ`. This folds J545's (S-a) (cone product
  identification) and (S-b) (cone radius `≥ Λ`); see its docstring for why the two are not
  separated (the case `θ = 2π`).
* **(S-c) Euclidean development lemma (no Bamler content)**
  `ConePolarSectorDevelopmentStatement`: a smooth, `θ`-periodic, injective-on-a-period polar
  chart pulling `g'_s` back to `dr² + r² dφ² + |dy|²` develops the shifted sector product of
  half-angle `α ≤ min (θ/2) (π/2)` and depth `r ≤ r(q)` injectively and isometrically.

Glue (proved): `α₀ = min (π e^{-Y}) (π/2)`; (S-a) gives `θ`, `c`, `Φ`, `p₀` with `Λ ≤ p₀.1`;
(S-c) at `r = Λ`, `α = min (θ/2) (π/2) ≥ α₀` gives `dev` with `dev 0 = Φ p₀`.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-S/P/R/W), (K′), (D), (D-K),
(K1), (K1-a), (SC) or (FX) is used; no `hessTensorAt`, no `NashRow*` input.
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

/-- **A flat cone polar chart of `C(S¹_θ) × ℝᵏ` in a regular chart at time `s`.** The map
`Φ(r, φ, y)` is smooth on `{r > 0}`, `θ`-periodic in `φ`, injective on `{r > 0, φ ∈ [0, θ)}`, and
pulls `g'_s` back to the flat cone metric `dr² + r² dφ² + |dy|²`. -/
def ConePolarChartOn {I : Set ℝ} {F : MetricFlow.{u} I} {k : ℕ} (c : F.RegularChart)
    (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin k) → c.Carrier) (θ s : ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 c.dim) ∞ Φ {p | 0 < p.1} ∧
    (∀ p : ℝ × ℝ × EuclideanSpace ℝ (Fin k), Φ (p.1, p.2.1 + θ, p.2.2) = Φ p) ∧
    InjOn Φ {p | 0 < p.1 ∧ p.2.1 ∈ Ico 0 θ} ∧
    ∀ p : ℝ × ℝ × EuclideanSpace ℝ (Fin k), 0 < p.1 →
      ∀ v : ℝ × ℝ × EuclideanSpace ℝ (Fin k),
        (c.metric s).inner (Φ p)
            (mfderiv 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 c.dim) Φ p v)
            (mfderiv 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 c.dim) Φ p v) =
          v.1 ^ 2 + p.1 ^ 2 * v.2.1 ^ 2 + ‖v.2.2‖ ^ 2

/-! ## (S-a) Bamler III obligation: the cone polar chart at radius `≥ Λ` -/

variable (E) in
/-- **(S-a) Bamler III obligation: regular slice balls of the slab limit sit in a flat cone
polar chart at cone radius `≥ Λ`** (Bamler III, `Lem_weak_bckwds_pseudo`, lines 7186–7199;
`Thm_limit_from_almost_cone`, lines 5742–5830, at `k = n - 2`). Hypotheses of (B3-b) on the
rows. Along every `𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows, a point `q` at a time
`s∞ ∈ [-131, -1]` whose slice ball `B(q, Λ)`, `Λ > 0`, lies in the regular part is `c(Φ p₀, s∞)`
for a regular chart `c`, a flat cone polar chart `Φ` of `C(S¹_θ) × ℝⁿ⁻²` for `g'_{s∞}` with
`θ ≥ 2π e^{-Y}`, and `p₀ = (r(q), φ(q), y(q))` with `Λ ≤ r(q)`.

*Why true.* Lines 7186–7199: the regular part of the `𝔽`-limit is
`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋` with `M'∞` the flat cone over a compact 1-dimensional link of length
`θ = 2π e^{W∞}`, possibly minus its vertex, and the slice `𝒳_{s∞}` the metric product (its
completion). `W∞ = lim Wᵢ ≥ -Y` (row entropy bound), so `θ ≥ 2π e^{-Y}`. The link is one circle:
by Bamler I Cor 5.11 points far out on a component of length `θ₁` have `𝒩(τ) → log (θ₁/2π)`
as `τ → ∞`, which must equal `W∞ = log (θ/2π)`, so `θ₁ = θ`. The limit is static on `(-∞, 0)`
(J117 almost static rows; the (a-1)/(a-2) argument), so `ℛ_{<0} = ℛ_{s∞} × (-∞, 0)` is one
regular chart `c` with `c.metric s∞` the flat cone product metric; `Φ` is its polar
parametrisation (arclength `φ` on `S¹_θ`). Radius: if `θ < 2π` the axis `{o} × ℝⁿ⁻²` is
singular (no smooth metric is locally isometric to a cone of angle `≠ 2π`), and the axis foot of
`q` lies at distance `r(q)` from `q`, so `B(q, Λ) ⊆ ℛ` forces `r(q) ≥ Λ` (J545's (S-b)). If
`θ = 2π` and the axis is singular, the same argument applies; if `θ = 2π` and the axis is
regular, `ℛ_{s∞} = ℝⁿ` and `Φ` is taken as polar coordinates about an axis `{o'} × ℝⁿ⁻²` at
distance `≥ Λ` from `q`. This last case is why J545's (S-b) is not separated as a statement
about a fixed `Φ`. Size: 250–400. Split next: (S-a1) static product chart `ℛ_{<0} = ℛ_{s∞} ×
(-∞, 0)` as one `RegularChart` (overlaps (a-2) `WeakBckwdsDevSlabLimitWorldlineChartStatement`);
(S-a2) the slice is `C(S¹_θ) × ℝⁿ⁻²` with `θ ≥ 2π e^{-Y}` (Thm 15.80 read in the `𝔽`-limit,
link one circle); (S-a3) the axis is singular for `θ < 2π`, and the axis foot is at distance
`r(q)`.

*Refute note.* Flat tori of growing size: the limit is the static `ℝⁿ`, `θ = 2π`, `Φ` polar
coordinates about an axis at distance `Λ` from `q`. Smoothed cone rows of angle `θ < 2π`: the
regular part is the cone minus its axis, `r(q) ≥ Λ` from `B(q, Λ) ⊆ ℛ`. Not vacuous: `θ`, `c`,
`Φ`, `p₀` are produced. -/
def WeakBckwdsDevSlabLimitConePolarChartStatement : Prop :=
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
  ∀ (slim : ℝ) (q : Rl.flow.SpaceTime),
    slim ∈ Icc (-131 : ℝ) (-1) → (q.time : ℝ) = slim →
  ∀ Λ : ℝ, 0 < Λ → LimitSliceBallRegular q Λ →
    ∃ (θ : ℝ) (c : Rl.flow.RegularChart) (hslim : slim ∈ c.times)
      (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → c.Carrier)
      (p₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))),
      2 * Real.pi * Real.exp (-Y) ≤ θ ∧ ConePolarChartOn c Φ θ slim ∧ Λ ≤ p₀.1 ∧
      c.toSpaceTime (Φ p₀, ⟨slim, hslim⟩) = q

/-! ## (S-c) the Euclidean development of a cone sector -/

/-- **(S-c) Euclidean development lemma: a flat cone polar chart develops a shifted sector
product** (Bamler III, lines 7186–7199, the polar development used in (b-2); no Bamler input).
For a flat cone polar chart `Φ` of `C(S¹_θ) × ℝᴺ⁻²` in a regular chart at time `s`, a point
`p₀ = (r₀, φ₀, y₀)` with `r₀ > 0`, a depth `0 < r ≤ r₀` and a half-angle `0 < α ≤ min (θ/2) (π/2)`,
there are `i ≠ j` and `dev : ℝᴺ → M'`, smooth, injective and Euclidean for `g'_s` on the shifted
sector product `{v | |vⱼ| cos α < (vᵢ + r) sin α}`, with `dev 0 = Φ p₀`.

*Why true.* Take `i = 0`, `j = 1`, `x(v) = (r₀ + v₀, v₁)` and
`dev v = Φ (‖x‖, φ₀ + arg x, y₀ + (v₂, …, v_{N-1}))`. On the sector `v₀ + r > 0`, so
`x₁ ≥ v₀ + r > 0` (`r ≤ r₀`) and `|x₂| cos α < x₁ sin α`, i.e. `|arg x| < α`; `arg` is smooth on
the right half plane, so `dev` is smooth there (`Φ` smooth on `{r > 0}`, an open set). Injective:
two angles in `(-α, α)` differ by less than `2α ≤ θ`, so by periodicity (both directions) and
injectivity on a period they agree, whence equal `‖x‖`, `arg x`, `y`, hence equal `v`.
Euclidean: by the chain rule and the polar identity
`(⟨x, u⟩/ρ)² + ρ² ((x₁u₂ - x₂u₁)/ρ²)² = |u|²`, `g'_s(d dev u, d dev u) = ‖u‖²`.
`dev 0 = Φ (r₀, φ₀ + arg (r₀, 0), y₀) = Φ p₀`. Size: 150–250 (polar coordinates of the right
half plane: smoothness, derivative, injectivity; the chain rule for `mfderiv`).

*Refute note.* `θ = 2π`, `Φ` the polar coordinates of `ℝ² × ℝᴺ⁻²` in the identity chart:
`dev` is the translation `v ↦ (r₀ e₀ + v)` rotated by `φ₀`, Euclidean on all of `ℝᴺ`. The bound
`r ≤ r₀` is needed (the vertex `-r e₀` must not pass beyond the axis), and `α ≤ θ/2` is needed
for injectivity. -/
def ConePolarSectorDevelopmentStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (c : F.RegularChart) (N : ℕ), 2 ≤ N →
  ∀ (θ s : ℝ) (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin (N - 2)) → c.Carrier),
    ConePolarChartOn c Φ θ s →
  ∀ (p₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin (N - 2))) (r α : ℝ), 0 < r → r ≤ p₀.1 → 0 < α →
    α ≤ θ / 2 → α ≤ Real.pi / 2 →
    ∃ (dev : EuclideanSpace ℝ (Fin N) → c.Carrier) (i j : Fin N), i ≠ j ∧
      LimitChartFlatSliceOn c dev (weakBckwdsDevSectorProduct i j r α) s ∧ dev 0 = Φ p₀

/-! ## The glue -/

/-- **(b-2-a) over (S-a) and (S-c).** `α₀ = min (π e^{-Y}) (π/2)`; (S-a) gives `θ ≥ 2π e^{-Y}`,
`c`, `Φ` and `p₀` with `Λ ≤ p₀.1`; (S-c) at depth `r = Λ` and half-angle
`α = min (θ/2) (π/2) ≥ α₀` gives `dev` with `dev 0 = Φ p₀`, so `c(dev 0, s∞) = q`. -/
theorem weakBckwdsDevSlabLimitSectorChart_of_children
    (hA : WeakBckwdsDevSlabLimitConePolarChartStatement.{u} E)
    (hC : ConePolarSectorDevelopmentStatement.{u}) :
    WeakBckwdsDevSlabLimitSectorChartStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hpi := Real.pi_pos
  have hexp := Real.exp_pos (-Y)
  refine ⟨min (Real.pi * Real.exp (-Y)) (Real.pi / 2), lt_min (by positivity) (by positivity),
    fun ξ hξ hD κ₀ Rl Cr hlim slim q hsl hqt Λ hΛ hreg => ?_⟩
  obtain ⟨θ, c, hslim, Φ, p₀, hθ, hΦ, hΛp, hq⟩ :=
    hA n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim slim q hsl hqt Λ hΛ hreg
  have hN : 2 ≤ Module.finrank ℝ E := hdim ▸ h2n
  have hθ2 : Real.pi * Real.exp (-Y) ≤ θ / 2 := by linarith
  have hθpos : 0 < θ / 2 := lt_of_lt_of_le (by positivity) hθ2
  have hα : 0 < min (θ / 2) (Real.pi / 2) := lt_min hθpos (by positivity)
  obtain ⟨dev, i, j, hij, hflat, hdev⟩ :=
    hC Rl.flow c (Module.finrank ℝ E) hN θ slim Φ hΦ p₀ Λ (min (θ / 2) (Real.pi / 2)) hΛ hΛp hα
      (min_le_left _ _) (min_le_right _ _)
  refine ⟨c, dev, hslim, i, j, Λ, min (θ / 2) (Real.pi / 2), hij, le_rfl,
    min_le_min hθ2 le_rfl, min_le_right _ _, hflat, ?_⟩
  rw [hdev]
  exact hq

/-- **(b-2) over (S-a) and (S-c)**, through J545's
`weakBckwdsDevSlabLimitRegularBallFlat_of_sectorChart`. -/
theorem weakBckwdsDevSlabLimitRegularBallFlat_of_conePolar
    (hA : WeakBckwdsDevSlabLimitConePolarChartStatement.{u} E)
    (hC : ConePolarSectorDevelopmentStatement.{u}) :
    WeakBckwdsDevSlabLimitRegularBallFlatStatement.{u} E :=
  weakBckwdsDevSlabLimitRegularBallFlat_of_sectorChart
    (weakBckwdsDevSlabLimitSectorChart_of_children hA hC)

end RicciFlow.Bamler.Structure
