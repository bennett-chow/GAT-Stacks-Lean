/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitConePolarChartProof

/-! # (R-23) the polar chart at a regular far-point limit: the split (job J614)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7186–7199 (`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`) and 7206–7277 (time-wise convergence at `t*`, the variance
and Chebyshev bounds (7262–7272)); `Thm_limit_from_almost_cone` (Thm 15.80), lines 5742–5770.

J601's (R-23) `WeakBckwdsDevSlabFarLimitRegularConePolarChartStatement` is closed here
(`weakBckwdsDevSlabFarLimitRegularConePolarChart_of_children`) over two children.

**Truth check of (R-3) on the limit alone (J601's caution).** It does not hold on the limit
alone, because the far condition is only a row condition. `∫ d_{s₀ₖ}(zₖ, ·) dν_{s₀ₖ} ≥ A₂` sits at
the row times `s₀ₖ`. No limit-level farness of `q` is a hypothesis. Two routes through the limit's
own `d_{s∞}` fail. First, a lower bound on `∫ d_{s∞}(q, ·) dμ_{s∞}` from the rows needs `W₁`
monotonicity in the wrong direction. Second, comparing the limit `d_{s∞}` with the length metric of
`ℛ_{s∞}` from below is `d_s|ℛ = d_g`, which is excluded. The transfer that works goes the other
way. It is an *upper* bound on the row integrals in terms of the limit cone geometry near `q ∈ ℛ`,
used by contraposition, and it needs only `d ≤` length:
* (limit side) the cone polar chart of `q`'s component, with `y`-coordinates `y∞`, centred at the
  Gaussian vertex, puts a uniform mass `m₀` of `μ_{s∞}` in the compact box
  `{ρ₀⁻¹ ≤ r ≤ ρ₀, 0 ≤ φ ≤ θ, |y| ≤ ρ₀}` of the same chart;
* (row side) smooth convergence on a compact set of `ℛ` that holds `q`, the box and a radial and
  `y` path between them gives two facts. First, `ν_{s₀ₖ}` puts mass `≥ m₀/2` on the image of the
  box. Second, `zₖ` is joined to it by a row path of length `≤ r(q) + |y∞(q)| + C(ρ₀) + o(1)`.
  Chebyshev around an `H_n`-centre (`Var ≤ 131 H_n`) then gives
  `∫ d(zₖ, ·) dν ≤ r(q) + |y∞(q)| + K(n, ρ₀, m₀)` eventually.
With `A₂ = Λ + K_y + K + 1` the far condition forces `r(q) ≥ Λ`. The cone structure (Thm 15.80)
is used in (R-2), and the row integrals pass through the upper bound in (R-3). No `W₁` lower
semicontinuity is used.

* (R-2) `WeakBckwdsDevSlabRegularLimitAnchoredPolarChartStatement`: limit side, Thm 15.80 chart
  with the anchor mass and `|y∞(q)| ≤ K_y`.
* (R-3) `WeakBckwdsDevSlabRowIntegralPolarChartBoundStatement`: row side, the eventual upper
  bound on the row integrals for every anchored polar chart through `q`.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1),
(K1-a), (SC), (FX) or the `CurvBall` leaves is used. There is no slice-level chain, no
`hessTensorAt`, no `NashRow*` input and no `hstar`.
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

/-- **The anchor mass of a polar chart.** The distinguished conjugate probability `μ_s` of the
pair `P` gives mass at least `m₀` to the slice image of the compact polar box
`{ρ₀⁻¹ ≤ r ≤ ρ₀, 0 ≤ φ ≤ θ, ‖y‖ ≤ ρ₀}` of `Φ` read in the regular chart `c` at time `s`. -/
def PolarChartAnchorMass {I : Set ℝ} {P : MetricFlowPair.{u} I} (c : P.flow.RegularChart)
    {k : ℕ} (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin k) → c.Carrier) (θ s : ℝ) (hs : s ∈ c.times)
    (ρ₀ m₀ : ℝ) : Prop :=
  ENNReal.ofReal m₀ ≤
    (P.conjugate.probability ⟨s, c.times_subset hs⟩ :
        Measure (P.flow.Slice ⟨s, c.times_subset hs⟩))
      (c.slice ⟨s, hs⟩ '' (Φ '' {p | p.1 ∈ Icc ρ₀⁻¹ ρ₀ ∧ p.2.1 ∈ Icc 0 θ ∧ ‖p.2.2‖ ≤ ρ₀}))

/-! ## (R-2) the anchored polar chart on the limit side -/

variable (E) in
/-- **(R-2) Bamler III obligation: the Thm 15.80 polar chart of a regular limit point, anchored
at the Gaussian vertex** (Bamler III, `Lem_weak_bckwds_pseudo`, lines 7186–7199;
`Thm_limit_from_almost_cone`, lines 5742–5770, at `k = n - 2`). Hypotheses of (B3-b) on the
rows. For every `C` there are `ρ₀ ≥ 1`, `m₀ > 0` and `K_y`, chosen before any subsequence, with
the following property. Take a slab limit `(κ₀, Rl, Cr)` and row points `zₖ` with `|y(zₖ)| ≤ C`
converging to a regular `q` at `s∞ ∈ [-131, -1]`. Then `q = c(Φ p₀, s∞)` for a cone polar chart
`Φ` of period `θ ∈ (0, 2π]` with `p₀.1 > 0` and `‖p₀.2.2‖ ≤ K_y`, whose polar box carries
`μ_{s∞}`-mass `≥ m₀`.

*Why true.* By Thm 15.80, `ℛ` is the static `(M' × ℝⁿ⁻²) × ℝ₋` with `M' ⊇ C(N')` minus the
vertex. `N'` is finitely many circles (compact link, l.5768). The density is
`(4πτ)^{-n/2} e^{-(r² + |y∞|²)/4τ - W∞}` with the vertex and `y∞ = 0` at the Gaussian centre.
Take `Φ` to be the arclength polar parametrisation of `q`'s component `C(S¹_{θ₁}) × ℝⁿ⁻²`, with
`y`-coordinate `y∞`. Then `θ = θ₁ ≤ 2π e^{W∞} ≤ 2π`. If the component is `ℝⁿ` (regular axis), use
polar coordinates about the vertex axis. If `q` lies on that axis, displace the axis by `1`.
`|y∞(q)| = lim |y(zₖ)| ≤ √(n-2) C` by local smooth convergence `y_i → y∞` near `q ∈ ℛ` (l.7192).
The box mass is `≥ c(n) θ₁ e^{-W∞}` for `ρ₀ = 3` and `τ = |s∞| ∈ [1, 131]`. Also `θ₁ ≥ ℓ_min(N_L)`
uniformly in the slab limit, by the (F-ang) argument (`N_L` fixed from `L`). Size: 200–300.
Split next: (R-2a) static cone chart of `q`'s component with `y = y∞` (coordinate with J600's
(A-1) and J611's polar period); (R-2b) the Gaussian density on `ℛ_{s∞}` and the box mass;
(R-2c) `|y∞(q)| ≤ √(n-2) C`.

*Refute note.* Flat tori of growing size: `ℛ = ℝⁿ`, `θ = 2π`, the Gaussian of `ℝⁿ`; the box about
the vertex axis has mass `≥ c(n)`. Smoothed cones of angle `θ < 2π`: the chart is forced, and
the box mass is `θ/(2π)·c(n)`. -/
def WeakBckwdsDevSlabRegularLimitAnchoredPolarChartStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C : ℝ, ∃ ρ₀ m₀ Ky : ℝ, 1 ≤ ρ₀ ∧ 0 < m₀ ∧
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k j, |y (L.subsequence (ξ k)) j (s₀ k) (z k)| ≤ C) →
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (slim : ℝ) (q : Rl.flow.SpaceTime),
    slim ∈ Icc (-131 : ℝ) (-1) → (q.time : ℝ) = slim →
    Tendsto (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop
      (𝓝 slim) →
    CentredLimitPointsConverge Cr κ
      (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      (fun k => z (κ₀ (κ k))) q →
    q ∈ Rl.flow.regularPart →
    ∃ (θ : ℝ) (c : Rl.flow.RegularChart) (hslim : slim ∈ c.times)
      (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → c.Carrier)
      (p₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))),
      0 < θ ∧ θ ≤ 2 * Real.pi ∧ ConePolarChartOn c Φ θ slim ∧ 0 < p₀.1 ∧
      c.toSpaceTime (Φ p₀, ⟨slim, hslim⟩) = q ∧ ‖p₀.2.2‖ ≤ Ky ∧
      PolarChartAnchorMass c Φ θ slim hslim ρ₀ m₀

/-! ## (R-3) the row integrals are bounded by the chart radius -/

variable (E) in
/-- **(R-3) Bamler III obligation: row integrals near a regular limit point are bounded by the
cone radius** (Bamler III, `Lem_weak_bckwds_pseudo`, lines 7192, 7206–7272; Bamler II
Thm 9.31 through the proved `limitRowSmoothConvergenceAlong'`). Hypotheses of (B3-b) on the rows.
For `ρ₀ ≥ 1` and `m₀ > 0` there is `K` with the following property. Take a slab limit, row points
`zₖ` at `s₀ₖ` converging to a regular `q` at `s∞ ∈ [-131, -1]`, and any polar chart `Φ` of period
`θ ∈ (0, 2π]` through `q = c(Φ p₀, s∞)` with `p₀.1 > 0` and anchor mass `m₀` in its `ρ₀`-box.
Then eventually `∫ d_{s₀ₖ}(zₖ, ·) dν_{s₀ₖ} ≤ p₀.1 + ‖p₀.2.2‖ + K`.

*Why true.* Let `Q ⊆ c.Carrier` be the compact `Φ`-image of the box, of the radial segment from
`p₀` to radius `clamp(p₀.1, ρ₀⁻¹, ρ₀)` and of the straight `y`-segment to the `ρ₀`-ball. All of it
is at `r ≥ min(p₀.1, ρ₀⁻¹) > 0`. Its `g'_{s∞}`-length is `≤ p₀.1 + ‖p₀.2.2‖ + 1`, and the box has
length-diameter `≤ (4 + 2π) ρ₀`. The rows converge smoothly on `Q × [s∞ - δ, s∞ + δ] ⊆ ℛ`,
including the densities `f_i → f∞` (Thm 9.31, l.7190; the proved
`limitRowSmoothConvergenceAlong'`), and `s₀ₖ - Tₖ → s∞`. Since `q ∈ ℛ`, the within-`ℭ` limit
`zₖ → q` is smooth convergence (Thm 9.31). So `d_{s₀ₖ}(zₖ, ψₖ(q)) → 0`, row lengths of the image
paths are within `o(1)` of the limit lengths, and `ν_{s₀ₖ}(ψₖ(box)) ≥ m₀/2` eventually. An
`H_n`-centre `z*` at `s₀ₖ` has `ν(B(z*, R)) > 1 - m₀/2` for `R² = 262 H_n/m₀`, which meets
`ψₖ(box)`. Then `∫ d(zₖ, ·) dν ≤ d(zₖ, w) + d(w, z*) + √(131 H_n)` for a common point `w`, which
gives `K = 2 + (4 + 2π) ρ₀ + R + √(131 H_n)`. Only `d ≤` length is used. Size: 200–300. Split
next: (R-3a) row path and mass transfer on a compact set of `ℛ` (Thm 9.31); (R-3b) the
`H_n`-centre/Chebyshev bound on a row (Bamler I, no limits).

*Refute note.* Flat tori of growing size: rows are flat and `ν` is the Gaussian. For a chart about
the vertex axis the bound is `|x(q)| ≤ r(q) + |y(q)| + K`. For a chart about a far axis, the anchor
hypothesis fails, which is why it is there. -/
def WeakBckwdsDevSlabRowIntegralPolarChartBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ρ₀ m₀ : ℝ, 1 ≤ ρ₀ → 0 < m₀ → ∃ K : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (slim : ℝ) (q : Rl.flow.SpaceTime),
    slim ∈ Icc (-131 : ℝ) (-1) → (q.time : ℝ) = slim →
    Tendsto (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop
      (𝓝 slim) →
    CentredLimitPointsConverge Cr κ
      (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      (fun k => z (κ₀ (κ k))) q →
    q ∈ Rl.flow.regularPart →
  ∀ (θ : ℝ) (c : Rl.flow.RegularChart) (hslim : slim ∈ c.times)
    (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → c.Carrier)
    (p₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))),
    0 < θ → θ ≤ 2 * Real.pi → ConePolarChartOn c Φ θ slim → 0 < p₀.1 →
    c.toSpaceTime (Φ p₀, ⟨slim, hslim⟩) = q →
    PolarChartAnchorMass c Φ θ slim hslim ρ₀ m₀ →
    ∀ᶠ k in atTop,
      (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ (κ₀ (κ k))))) (s₀ (κ₀ (κ k)))
          (z (κ₀ (κ k))) w
        ∂(conjugateKernelMeasure (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
          (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (X (L.subsequence (ξ (κ₀ (κ k))))).time
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.basepoint (s₀ (κ₀ (κ k))))) ≤
        p₀.1 + ‖p₀.2.2‖ + K

/-! ## The glue -/

/-- **(R-23) over (R-2) and (R-3).** (R-2) gives `ρ₀`, `m₀`, `K_y` for `C`, and (R-3) gives `K`
for `ρ₀`, `m₀`. Take `A₂ = Λ + K_y + K + 1`. At the regular far-point limit `q`, (R-2) gives
the anchored chart `(θ, c, Φ, p₀)` with `‖p₀.2.2‖ ≤ K_y`. (R-3) applied to that chart gives some
index `k` with row integral `≤ p₀.1 + ‖p₀.2.2‖ + K`. The far condition says the row integral is
`≥ A₂`, so `p₀.1 ≥ Λ + 1`. -/
theorem weakBckwdsDevSlabFarLimitRegularConePolarChart_of_children
    (hchart : WeakBckwdsDevSlabRegularLimitAnchoredPolarChartStatement.{u} E)
    (hbound : WeakBckwdsDevSlabRowIntegralPolarChartBoundStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitRegularConePolarChartStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C Λ hΛ
  obtain ⟨ρ₀, m₀, Ky, hρ₀, hm₀, hR2⟩ := hchart n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  obtain ⟨K, hR3⟩ := hbound n hdim h2n Y X D ε y U ψ hrows t ht L hL ρ₀ m₀ hρ₀ hm₀
  refine ⟨Λ + Ky + K + 1, fun _D' ξ hξ hD s₀ z hs₀ hlo _hup hy κ₀ Rl Cr hlim κ hκ slim q hsl
    hqt hst hconv hreg => ?_⟩
  obtain ⟨θ, c, hslim, Φ, p₀, hθ, hθ2, hΦ, hp₀, hq, hKy, hanc⟩ :=
    hR2 ξ hξ hD s₀ z hs₀ hy κ₀ Rl Cr hlim κ hκ slim q hsl hqt hst hconv hreg
  obtain ⟨k, hk⟩ := (hR3 ξ hξ hD s₀ z hs₀ κ₀ Rl Cr hlim κ hκ slim q hsl hqt hst hconv hreg θ c
    hslim Φ p₀ hθ hθ2 hΦ hp₀ hq hanc).exists
  refine ⟨θ, c, hslim, Φ, p₀, hθ, hΦ, ?_, hq⟩
  have hfar := hlo (κ₀ (κ k))
  linarith

end RicciFlow.Bamler.Structure
