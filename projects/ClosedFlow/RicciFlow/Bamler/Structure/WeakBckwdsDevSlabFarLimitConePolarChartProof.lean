/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitRegularBallPrimeProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitChartRegularProof

/-! # (F-reg) the far-point limit in a polar chart: the split (job J601)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7186–7199 (the splitting `ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`) and Claim `Cl_x_pp_no_expansion`, lines
7240–7277; `Thm_limit_from_almost_cone` (Thm 15.80), lines 5742–5770.

J589's (F-reg) `WeakBckwdsDevSlabFarLimitConePolarChartStatement` is closed here over two
children, glued by J544's proved regular-point lemma `weakBckwdsDevSlabLimitChartRegular`.

* (R-1) `WeakBckwdsDevSlabFarLimitChartPointStatement`: once `A₀ ≥ A₁(C)`, the far-point limit
  `q` lies in the image of some regular chart at the time `s∞`. This is the content of
  `Cl_x_pp_no_expansion`. J544 then gives `q ∈ ℛ`.
* (R-23) `WeakBckwdsDevSlabFarLimitRegularConePolarChartStatement`: (F-reg) with the extra
  hypothesis `q ∈ ℛ`. This is the ℛ-level cone geometry. Its planned split is (R-2), a static
  polar chart of `q`'s component from Thm 15.80, and (R-3), the bound `r(q) ≥ Λ`.

**Truth.** Both children follow from (F-reg). The conclusion of (F-reg) puts `q = c(Φ p₀, s∞)`
in the image of a chart at `s∞`, which is (R-1) with `A₁ = A₀(C, 1)`. (R-23) is (F-reg) with one
more hypothesis. So the split loses no truth. The children's docstrings give the direct reasons.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1),
(K1-a), (SC), (FX) or the `CurvBall` leaves is used. The slice-level chain (S-a)/(S-a2..4)/hb1/hb2
is not used. There is no `hessTensorAt`, no `NashRow*` input and no `hstar`.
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

/-! ## (R-1) far-point limits are chart points -/

variable (E) in
/-- **(R-1) Bamler III obligation: limits of far points are chart points** (Bamler III,
`Lem_weak_bckwds_pseudo`, Claim `Cl_x_pp_no_expansion`, lines 7240–7277). Hypotheses of (B3-b)
and the far-point binders of (F-reg). For every `C` there is `A₁` such that the far-point limit
`q` at `s∞ ∈ [-131, -1]` is `c(x, s∞)` for a regular chart `c` of the slab limit.

*Why true* (lines 7240–7277). The far points satisfy `∫ d(zₖ, ·) dν ≥ A₁` and `|y(zₖ)| ≤ C`.
The source's chain is the following. First, the `W₁`-distance to `ν_{x∞}` is large and the
variance and `|y|` are bounded. Second, the splitting (7186–7199) makes the ball around such a
point a Euclidean ball of radius `A'(A₁)`. Third, the rows have `|Rm| → 0` on parabolic
neighbourhoods of `zₖ`, from pseudolocality in the rows: use the proved (SC-P)
`weakBckwdsDevPseudolocalFlatBall` and J575's moving-ball curvature transfer. Fourth, Bamler II
Thm 9.31 (smooth convergence under a curvature-radius floor) puts `q` in the image of a chart.
Copy the source arguments; do not cite (SC)/(FX)/`CurvBall`.
Also implied by (F-reg) with `A₁ = A₀(C, 1)`.
Size: 200–300. Split next: (R-1a) a row curvature-radius floor at `zₖ` on a backward parabolic
neighbourhood of fixed size; (R-1b) a curvature-radius floor converts to chart membership of
the limit point (Thm 9.31, named Bamler II input).

*Refute note.* Smoothed cone rows of angle `θ < 2π`: tip points are singular, but they have
`∫ d(zₖ, ·) dν ≤ C(n, Y)` and so are excluded once `A₁` is large. -/
def WeakBckwdsDevSlabFarLimitChartPointStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C : ℝ, ∃ A₁ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, A₁ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k)))) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k))) ≤ D') →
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
    ∃ (c : Rl.flow.RegularChart) (hslim : slim ∈ c.times) (x : c.Carrier),
      c.toSpaceTime (x, ⟨slim, hslim⟩) = q

/-! ## (R-23) the polar chart at a regular far-point limit -/

variable (E) in
/-- **(R-23) Bamler III obligation: a regular far-point limit sits in a flat cone polar chart
at cone radius `≥ Λ`** (Bamler III, `Lem_weak_bckwds_pseudo`, lines 7186–7199 and 7264–7277;
`Thm_limit_from_almost_cone`, lines 5742–5770). This is (F-reg) with the extra hypothesis
`q ∈ ℛ`.

*Why true.* It is (F-reg) with one more hypothesis. Directly: by Thm 15.80 at `k = n - 2`,
`ℛ` is the static `(M' × ℝⁿ⁻²) × ℝ₋` with `M' ⊇ C(N')` minus the vertex and `N'` a finite union
of circles. The component of `q ∈ ℛ_{s∞}` is `C(S¹_{θ₁}) × ℝⁿ⁻²` minus the axis, or `ℝⁿ`; in the
latter case choose an axis at distance `≥ Λ` from `q`. The arclength polar parametrisation of
that component is one static chart `Φ` with `p₀ = (r(q), φ(q), y∞(q))`. For the radius, the
far points give `∫ d(q, ·) dν ≥ A₀ - C(n)` and `|y∞(q)| ≤ C`. The variance bound and the mass
share of `q`'s component give `∫ d(q, ·) dν ≤ r(q) + C + C(n, L)`. The second bound uses only
`d_s ≤` the length metric of `ℛ_{s∞}`: go in to the axis and back out.

*Caution for (R-3).* The row integrals are at the row times `s₀ₖ`, and `q` is at `s∞`. `W₁`
monotonicity, `d^{t}_{W₁}(ν_{z;t}, ν_t) ≤ ∫ d_s(z, ·) dν_s` for `t ≤ s`, points the wrong way
for a lower bound in the limit. The transfer has to use the smooth convergence near `q ∈ ℛ`,
or a time of time-wise convergence as at line 7212. Size: 250–350. Split next:
(R-2) a static polar chart of `q`'s component (Thm 15.80; coordinate by name with J600's
(A-1) if it states one); (R-3) `r(q) ≥ Λ` from the two integral bounds.

*Refute note.* Flat tori of growing size: `ℛ = ℝⁿ` static, `Φ` polar coordinates about an
axis at distance `Λ` from `q`, `θ = 2π`. -/
def WeakBckwdsDevSlabFarLimitRegularConePolarChartStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C Λ : ℝ, 0 < Λ → ∃ A₂ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, A₂ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k)))) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k))) ≤ D') →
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
      0 < θ ∧ ConePolarChartOn c Φ θ slim ∧ Λ ≤ p₀.1 ∧
      c.toSpaceTime (Φ p₀, ⟨slim, hslim⟩) = q

/-! ## The glue -/

/-- **(F-reg) over (R-1) and (R-23).** (R-1) gives `A₁(C)` and (R-23) gives `A₂(C, Λ)`; take
`A₀ = max A₁ A₂`. At the far-point limit `q`, (R-1) gives a chart point `c(x, s∞) = q`. J544's
proved `weakBckwdsDevSlabLimitChartRegular` makes it regular, and (R-23) gives the polar chart. -/
theorem weakBckwdsDevSlabFarLimitConePolarChart_of_children
    (hpt : WeakBckwdsDevSlabFarLimitChartPointStatement.{u} E)
    (hcone : WeakBckwdsDevSlabFarLimitRegularConePolarChartStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitConePolarChartStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C Λ hΛ
  obtain ⟨A₁, hA₁⟩ := hpt n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  obtain ⟨A₂, hA₂⟩ := hcone n hdim h2n Y X D ε y U ψ hrows t ht L hL C Λ hΛ
  refine ⟨max A₁ A₂, fun D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim κ hκ slim q hsl hqt hst
    hconv => ?_⟩
  obtain ⟨c, hslim, x, hq⟩ := hA₁ D' ξ hξ hD s₀ z hs₀
    (fun k => (le_max_left _ _).trans (hlo k)) hup hy κ₀ Rl Cr hlim κ hκ slim q hsl hqt hst
    hconv
  have hreg : q ∈ Rl.flow.regularPart := by
    rw [← hq]
    exact weakBckwdsDevSlabLimitChartRegular n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD
      κ₀ Rl Cr hlim c slim hslim hsl x
  exact hA₂ D' ξ hξ hD s₀ z hs₀ (fun k => (le_max_right _ _).trans (hlo k)) hup hy κ₀ Rl Cr
    hlim κ hκ slim q hsl hqt hst hconv hreg

end RicciFlow.Bamler.Structure
