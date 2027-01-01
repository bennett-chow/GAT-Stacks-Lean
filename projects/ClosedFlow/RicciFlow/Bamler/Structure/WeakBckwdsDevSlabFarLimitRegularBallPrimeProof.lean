/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitRegularLevelRedesign
import RicciFlow.Bamler.Structure.ConePolarSectorDevelopmentProof

/-! # (b-1′) the far-point limit carries a developed sector chart: the split (job J589)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7186–7199 and 7240–7277; `Thm_limit_from_almost_cone` (Thm 15.80), lines 5742–5770.

J576's (b-1′) `WeakBckwdsDevSlabFarLimitRegularBallStatement'` is closed here over two Bamler
children and the proved Euclidean lemma (S-c) `conePolarSectorDevelopment` (J566).

**Truth check of the angle floor.** The floor holds and `α₀` depends on `L` only, but it should
not be read from the field `L.Link`. Write `N_L = {x ∈ L.Limit | f∞(x) = W∞ + 1/(4 τ∞), y∞(x) = 0}`.
* Fix any slab limit `Rl` (any `ξ`, `κ₀`). Thm 15.80 at `k = n - Δ = n - 2` makes `ℛ(Rl)` the
  constant flow `(M' × ℝⁿ⁻²) × ℝ₋` with `M' ⊇ C(N')` minus the vertex and `N'` a *compact*
  1-manifold (l.5768), so `N'` is finitely many circles, and `ν(ℛ_s) = 1` at every `s < 0`
  from `vol N' = 2π e^{W∞}` (l.5766).
* At `s = -τ∞`, smooth convergence on `ℛ` and `IsRowMaximal` (row points with a curvature-radius
  floor and bounded potential are captured by `L`) give an isometric open embedding
  `ℛ_{-τ∞}(Rl) → L.Limit` that preserves `f∞` and `y∞`. Both sides have Gaussian mass `1`, so the
  image is dense. Flowing along `∇√q∞` and `∇y∞`, every component of `N_L` meets the image, so
  `N_L` is the image of `N'`. Hence `N_L` is finitely many circles. It is defined from `L` alone,
  and every slab limit along every further subsequence has its link circles among those of `N_L`.
* A polar chart `Φ` of period `θ > 0` in a regular chart at `s ∈ [-131, -1]` (`ConePolarChartOn`)
  is an isometric copy of `C(S¹_θ) × ℝⁿ⁻²` minus the axis in one component of `ℛ_s`. Holonomy and
  injectivity on a period give `θ = ℓ(component)` or `θ = 2π`. So `α₀ = min (ℓ_min(N_L)/2) (π/2)`
  works. No angle can tend to `0` along the far points: all far limits land in the finitely
  many components of `N_L`.
* **Gap in J576's choice `α₀ = min (ℓ_min(L.Link)/2) (π/2)`.** No field of `SplitConeLimitGen`
  says that the cone image is all of `{q∞ > 0}`. `cone_measure` only describes the measure on
  the image, and `IsRowMaximal` gives mass `1` for all of `L.Limit`. If the true link has two
  circles, an `L` whose `Link` is one of them satisfies every field. A far point can then lie
  on the other circle's cone, which may be shorter than `2 α₀`. A Euclidean sector of half-angle
  `α > θ₂/2` does not embed injectively in `C(S¹_{θ₂})` far out, since
  `R sin α ≤ (R + r) sin (θ₂/2)` as `R → ∞`. Taking `ℓ_min` over `N_L` repairs this. The frozen
  statement is unaffected, because `α₀` is existential.
* Hypothesis `0 < θ` in (F-ang) is needed: with `θ ≤ 0` the injectivity clause of
  `ConePolarChartOn` is vacuous, so any polar chart has period `0` too.

**Children.**
* (F-ang) `WeakBckwdsDevSlabFarLimitAngleFloorStatement`: the floor above.
* (F-reg) `WeakBckwdsDevSlabFarLimitConePolarChartStatement`: the far-point limit `q` is
  `c(Φ p₀, s∞)` for a polar chart of positive period with cone radius `p₀.1 ≥ Λ`.
* (F-dev) is (S-c) `ConePolarSectorDevelopmentStatement`, PROVED (`conePolarSectorDevelopment`).

The glue `weakBckwdsDevSlabFarLimitRegularBall'_of_children` takes `α₀' = min α₀ (π/2)`,
depth `r = Λ` and half-angle `α = min (θ/2) (π/2) ≥ α₀'`.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1),
(K1-a), (SC), (FX) or the `CurvBall` leaves is used; no `hessTensorAt`, no `NashRow*` input.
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

/-! ## (F-ang) the angle floor, fixed from `L` -/

variable (E) in
/-- **(F-ang) Bamler III obligation: a polar-chart angle floor fixed from `L`** (Bamler III,
`Lem_weak_bckwds_pseudo`, lines 7186–7199; `Thm_limit_from_almost_cone`, lines 5742–5770,
at `k = n - 2`). Hypotheses of (B3-b) on the rows. There is `α₀ > 0`, chosen before any
subsequence, such that every flat cone polar chart `Φ` of positive period `θ`, in any regular
chart of any `𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows at a time `s ∈ [-131, -1]`, has
`θ ≥ 2 α₀`.

*Why true* (module docstring). Let `N_L ⊆ L.Limit` be the level set `{q∞ = 1, y∞ = 0}`. For
each slab limit, `ℛ` is static with link `N'` a compact 1-manifold (Thm 15.80, l.5768). The map
`ℛ_{-τ∞} → L.Limit` given by `IsRowMaximal` is an `f∞`- and `y∞`-preserving isometric open
embedding with dense image (both masses are `1`), and it carries `N'` onto `N_L`. The image of `Φ`
lies in one component `C(S¹_{θ₁}) × ℝⁿ⁻²` minus the axis, or in `ℝⁿ`. Holonomy and injectivity
on a period force `θ = θ₁` or `θ = 2π`. Take `α₀ = min (ℓ_min(N_L)/2) (π/2)`. Size: 250–350
(split next: (F-ang-1) the embedding `ℛ_{-τ∞} → L.Limit` and `N_L` compact with finitely many
components; (F-ang-2) the period of a polar chart is a link length or `2π`).

*Refute note.* Flat tori of growing size: `ℛ = ℝⁿ`, every polar chart has `θ = 2π`, so `α₀ = π/2`
works. Without `0 < θ` the statement would be false (period `0`). -/
def WeakBckwdsDevSlabFarLimitAngleFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ α₀ : ℝ, 0 < α₀ ∧
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ s : ℝ, s ∈ Icc (-131 : ℝ) (-1) →
  ∀ (c : Rl.flow.RegularChart), s ∈ c.times →
  ∀ (θ : ℝ) (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → c.Carrier),
    0 < θ → ConePolarChartOn c Φ θ s → 2 * α₀ ≤ θ

/-! ## (F-reg) the far-point limit in a polar chart at cone radius `≥ Λ` -/

variable (E) in
/-- **(F-reg) Bamler III obligation: limits of far points sit in a flat cone polar chart at cone
radius `≥ Λ`** (Bamler III, `Lem_weak_bckwds_pseudo`, lines 7186–7199 and 7240–7277;
`Thm_limit_from_almost_cone`, lines 5742–5770). Hypotheses of (B3-b) and the far-point binders of
(b-1′). For every `C` and `Λ > 0` there is `A₀` such that the far-point limit `q` at
`s∞ ∈ [-131, -1]` is `c(Φ p₀, s∞)` for a regular chart `c` and a flat cone polar chart `Φ` of
period `θ > 0` for `g'_{s∞}`, with `Λ ≤ p₀.1`.

*Why true.* By Thm 15.80, `ℛ` is the static `(M' × ℝⁿ⁻²) × ℝ₋` with `M' ⊇ C(N')` minus the
vertex. `ν_{x∞; s}(𝒮_s) = 0` at every `s` (mass identity), so `ℛ_s` is dense (J571). The far points
satisfy `∫ d_{s₀ₖ}(zₖ, ·) dν ≥ A₀` and `|y(zₖ)| ≤ C`, so in the limit `∫ d(q, ·) dν ≥ A₀ - C(n)`
and `|y∞(q)| ≤ C`. That `q ∈ ℛ` is Claim `Cl_x_pp_no_expansion` (l.7240–7277): pseudolocality in
the rows gives a curvature-radius floor at `zₖ`, then J544's regular-point lemma applies. This
must be done as in the source, not through (SC)/(FX)/`CurvBall`. Write `ℓⱼ` for the length of
`q`'s circle. `Var ≤ H_n |s∞|` and the mass share `ℓⱼ/ℓ(N') ≥ ℓ_min(N_L)/(2π e^{W∞})` bound
`∫ d(q, ·) dν ≤ r(q) + C + C(n, L)`, so `r(q) ≥ Λ` once `A₀ ≥ Λ + C + C(n, L) + C(n)`.
The component of `q` is `C(S¹_{θ₁}) × ℝⁿ⁻²` minus the axis, or `ℝⁿ`; in the latter case choose
the axis at distance `≥ Λ` from `q`. It is one static regular chart, and `Φ` is its arclength
polar parametrisation with `p₀ = (r(q), φ(q), y∞(q))`. No `d_s`-ball conclusion and no
`d_s = d_g` are used. Size: 300–400 (split next: (F-reg-1) `q ∈ ℛ`; (F-reg-2) static polar chart
of `q`'s component; (F-reg-3) `r(q) ≥ Λ` from the two integral bounds).

*Refute note.* Flat tori of growing size: `ℛ = ℝⁿ` static, `Φ` polar coordinates about an axis
at distance `Λ` from `q`, `θ = 2π`. Not vacuous: `θ`, `c`, `Φ`, `p₀` are produced. -/
def WeakBckwdsDevSlabFarLimitConePolarChartStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C Λ : ℝ, 0 < Λ → ∃ A₀ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, A₀ ≤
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
    ∃ (θ : ℝ) (c : Rl.flow.RegularChart) (hslim : slim ∈ c.times)
      (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → c.Carrier)
      (p₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))),
      0 < θ ∧ ConePolarChartOn c Φ θ slim ∧ Λ ≤ p₀.1 ∧
      c.toSpaceTime (Φ p₀, ⟨slim, hslim⟩) = q

/-! ## The glue -/

/-- **(b-1′) over (F-ang), (F-reg) and (F-dev) = (S-c).** (F-ang) gives `α₀`; set
`α₀' = min α₀ (π/2)`. For `C` and `Λ`, (F-reg) gives `A₀`. At the far-point limit `q` it gives
`θ > 0`, `c`, `Φ` and `p₀` with `Λ ≤ p₀.1`, and (F-ang) gives `θ ≥ 2 α₀`. Apply (S-c) at depth
`r = Λ` and half-angle `α = min (θ/2) (π/2)`. Then `α₀' ≤ α ≤ π/2`, and `dev 0 = Φ p₀`. -/
theorem weakBckwdsDevSlabFarLimitRegularBall'_of_children
    (hang : WeakBckwdsDevSlabFarLimitAngleFloorStatement.{u} E)
    (hreg : WeakBckwdsDevSlabFarLimitConePolarChartStatement.{u} E)
    (hdev : ConePolarSectorDevelopmentStatement.{u}) :
    WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨α₀, hα₀, hfloor⟩ := hang n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hpi := Real.pi_pos
  refine ⟨min α₀ (Real.pi / 2), lt_min hα₀ (by positivity), fun C Λ hΛ => ?_⟩
  obtain ⟨A₀, hA⟩ := hreg n hdim h2n Y X D ε y U ψ hrows t ht L hL C Λ hΛ
  refine ⟨A₀, fun D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim κ hκ slim q hsl hqt hst
    hconv => ?_⟩
  obtain ⟨θ, c, hslim, Φ, p₀, hθ, hΦ, hΛp, hq⟩ :=
    hA D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim κ hκ slim q hsl hqt hst hconv
  have hθ2 : α₀ ≤ θ / 2 := by
    have := hfloor ξ hξ hD κ₀ Rl Cr hlim slim hsl c hslim θ Φ hθ hΦ
    linarith
  have hN : 2 ≤ Module.finrank ℝ E := hdim ▸ h2n
  have hα : 0 < min (θ / 2) (Real.pi / 2) := lt_min (by linarith) (by positivity)
  obtain ⟨dev, i, j, hij, hflat, hdev0⟩ :=
    hdev Rl.flow c (Module.finrank ℝ E) hN θ slim Φ hΦ p₀ Λ (min (θ / 2) (Real.pi / 2)) hΛ hΛp
      hα (min_le_left _ _) (min_le_right _ _)
  refine ⟨c, dev, hslim, i, j, Λ, min (θ / 2) (Real.pi / 2), hij, le_rfl,
    min_le_min hθ2 le_rfl, min_le_right _ _, hflat, ?_⟩
  rw [hdev0]
  exact hq

/-- **(b-1′) over (F-ang) and (F-reg) alone**: (F-dev) is J566's proved
`conePolarSectorDevelopment`. -/
theorem weakBckwdsDevSlabFarLimitRegularBall'_of_angle_of_polar
    (hang : WeakBckwdsDevSlabFarLimitAngleFloorStatement.{u} E)
    (hreg : WeakBckwdsDevSlabFarLimitConePolarChartStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E :=
  weakBckwdsDevSlabFarLimitRegularBall'_of_children hang hreg conePolarSectorDevelopment

end RicciFlow.Bamler.Structure
