/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitDesign

/-! # (B3) far points converge into a flat static region: the split (J230)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7186–7199 (the `𝔽`-limit of the rows is static, `ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`, `M'∞` a flat
2-dimensional cone) and 7270–7277 (a point of `ℛ_{t*}` at `W₁`-distance `≥ A/2` from
`ν_{x∞; t*}` with `|y∞| ≤ C` has a relatively compact Euclidean ball `B(z'∞, A')`).

J215's (B3) `WeakBckwdsDevSlabFarLimitFlatRegionStatement` is closed here
(`weakBckwdsDevSlabFarLimitFlatRegion_of_children`) over three children:

* **(B3-c) Bamler II input** `WeakBckwdsDevSlabFarPointCaptureStatement`: far points at bounded
  `W₁` distance converge within the correspondence, along a further subsequence, to a point
  `q` of the limit at a time `s∞ ∈ [-131, -1]` (compactness of the shifted times and point
  compactness under `𝔽`-convergence; no Bamler III content).
* **(B3-b) Bamler III obligation** `WeakBckwdsDevSlabFarLimitFlatSliceStatement`: every such
  limit `q` of far points lies in `ℛ` and carries a flat (Euclidean) ball of radius `4R + 3` in
  its time slice (the split cone geometry, cone radius `≥ A₀ - C - C(n)`).
* **(B3-a) Bamler III obligation** `WeakBckwdsDevSlabLimitStaticExtensionStatement`: the limit
  is static on `[-131, -1]`, so a flat slice region at a time of `[-131, -1]` extends, through
  the worldlines, to a flat static region over `[-131, -1]` (radius `ρ' < ρ`), agreeing with the
  slice region at the given time.

Glue (proved): (B3-c) gives `κ`, `s∞`, `q`; (B3-b) gives `c`, `e`, `w∞` with `c(e w∞, s∞) = q`
and a flat slice ball of radius `4R + 3`; (B3-a) at `ρ = 4R + 3`, `ρ' = 4R + 2` gives the static
region and `c'(e' w∞, s∞) = c(e w∞, s∞) = q` (`‖w∞‖ < 1 < 4R + 2`).

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-S/P/R/W), (K′), (D), (D-K),
(K1), (K1-a), (SC) or (FX) is used.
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

/-! ## (B3-c) Bamler II input: capture of far points -/

variable (E) in
/-- **(B3-c) Bamler II input: far points at bounded `W₁` distance are captured by the slab limit.**
Hypotheses of (B3) without `A₀` and the `y` bound. Along every `𝔽`-limit `(κ₀, Rl, Cr)` of the
slab rows, points `zₖ` at times `s₀ₖ ∈ [Tₖ - 131, tₖ]` with `∫ d_{s₀ₖ}(zₖ, ·) dν_{xₖ,Tₖ; s₀ₖ} ≤ D'`
converge within `Cr`, along a further subsequence `κ`, to a point `q` of the limit at a time
`s∞ ∈ [-131, -1]`, and the shifted times converge to `s∞`.

*Why true.* `tₖ ≤ Tₖ - 1` (`ht`), so the shifted times `s₀ₖ - Tₖ` lie in `[-131, -1]`; pass to
a subsequence along which they converge to `s∞`. Bamler II point compactness under
`𝔽`-convergence within a correspondence (cited by J215 as Thm 6.45; uniform on compact time
intervals here, the bad set being `∅`, and the limit future continuous, both fields of
`IsLimitRowSlabLimit`): the `W₁` bound is `d_{W₁}(δ_{zₖ}, ν_{pole; s₀ₖ}) ≤ D'`, so the kernels
`ν_{zₖ}` are tight and subconverge to the kernel of a point `q ∈ 𝒳_{s∞}`. No Bamler III content.
Size: 150–300 (the shifted-time extraction is 20 lines; the point compactness is the input).

*Refute note.* Flat tori of growing size with the identity correspondence: `q` is the limit of
`zₖ` in `ℝⁿ` (bounded by the `W₁` bound) at time `s∞`. -/
def WeakBckwdsDevSlabFarPointCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k))) ≤ D') →
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ (slim : ℝ) (q : Rl.flow.SpaceTime),
      slim ∈ Icc (-131 : ℝ) (-1) ∧ (q.time : ℝ) = slim ∧
      Tendsto (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop
        (𝓝 slim) ∧
      CentredLimitPointsConverge Cr κ
        (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
        (fun k => z (κ₀ (κ k))) q

/-! ## (B3-b) Bamler III obligation: a flat slice ball at limits of far points -/

variable (E) in
/-- **(B3-b) Bamler III obligation: limits of far points carry a flat slice ball** (Bamler III,
`Lem_weak_bckwds_pseudo`, lines 7186–7199 and 7262–7277). Hypotheses of (B3). There is
`A₀ = A₀(C, R, rows)` such that, along every `𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows and every
further subsequence `κ`, if the far points converge within `Cr` to `q` at the time
`s∞ = lim (s₀ₖ - Tₖ) ∈ [-131, -1]`, then `q = c(e w∞, s∞)` for a regular chart `c` and a map
`e : B(0, 4R + 3) → M'` that is smooth, injective and Euclidean for `g'_{s∞}`, with `‖w∞‖ < 1`.

*Why true.* By lines 7186–7199 (`Thm_limit_from_almost_cone`, strong `(n-2)`-splitting) the
regular part of the limit at `s∞ < 0` is `M'∞ × ℝⁿ⁻²` with `M'∞ = C(S¹_θ)` flat,
`θ ∈ [2π e^{-Y}, 2π]`, the singular set the axis `{o} × ℝⁿ⁻²`, and `y_{k,j} → y∞,j` smoothly on
`ℛ`. `W₁` continuity under convergence within `Cr` gives `∫ d(q, ·) dν_{x∞; s∞} ≥ A₀`, and
`∫ yⱼ dν_{zₖ; s} = yⱼ(zₖ) + o(1)` with `ν_q(𝒮) = 0` gives the axis offset `|y∞| ≤ C` along the
kernel of `q`; on the Gaussian cone these force `q ∈ ℛ` at cone radius `≥ A₀ - C - C(n)`. For
`A₀` with `θ (A₀ - C - C(n)) > 8R + 6` the ball `B(q, 4R + 3)` avoids the axis and is
isometric to a Euclidean ball (developing map at `q`, `w∞ = 0`). Size: 300–400 (split next:
limit `W₁` and `y` bounds; cone radius; developing map).

*Refute note.* Flat tori of growing size: `Rl` the static `ℝⁿ` flow, `c` the identity chart,
`e = q + ·`, `w∞ = 0`. Not vacuous: `c`, `e`, `w∞` are produced. -/
def WeakBckwdsDevSlabFarLimitFlatSliceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C R : ℝ, 0 < R → ∃ A₀ : ℝ, ∀ D' : ℝ,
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
    ∃ (c : Rl.flow.RegularChart)
      (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier)
      (wlim : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hslim : slim ∈ c.times),
      ‖wlim‖ < 1 ∧ LimitChartFlatStaticRegion c e (4 * R + 3) slim slim ∧
      c.toSpaceTime (e wlim, ⟨slim, hslim⟩) = q

/-! ## (B3-a) Bamler III obligation: the slab limit is static on `[-131, -1]` -/

variable (E) in
/-- **(B3-a) Bamler III obligation: flat slice regions of the slab limit extend statically over
`[-131, -1]`** (Bamler III, `Lem_weak_bckwds_pseudo`, lines 7186–7199: `ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`;
J117 `weakBckwdsDevSlabRowsAlmostStatic`). Along every `𝔽`-limit `(κ₀, Rl, Cr)` of the slab
rows: if a regular chart `c` carries, at a time `s∞ ∈ [-131, -1]`, a map `e : B(0, ρ) → M'`
that is smooth, injective and Euclidean for `g'_{s∞}`, then for every `0 < ρ' < ρ` there are a
regular chart `c'` with `[-131, -1] ⊆ interior c'.times` and a flat static region
`e' : B(0, ρ') → c'.Carrier` over `[-131, -1]` with `c'(e' w, s∞) = c(e w, s∞)` on `B(0, ρ')`.

*Why true.* The slab rows are almost static with tolerance `→ 0` on the scale-1 windows
`[Tₖ - ε⁻¹, Tₖ - ε]` (J117), so the limit is static on `(-∞, 0)`: `ℛ ∩ 𝒳_{<0}` is the product
`ℛ_{-1} × (-∞, 0)` with time-independent metric and `∂_t` the time vector (lines 7186–7199,
Thm 9.31 smooth convergence of `∂_t g`). The flat region `c(e(B(0, ρ)), s∞) ⊆ ℛ_{s∞}` is then
carried by the worldlines over `(-132, -1/2)` inside `ℛ`; the open set it sweeps, with the
time-independent metric, is the chart `c'` (any open subset of `ℛ` with `∂_t` is a regular
chart), and `e'` is `e` read through the worldlines; the pullbacks stay Euclidean since the
metric does not depend on time. Size: 250–400 (staticness of the `𝔽`-limit; the worldline
chart).

*Refute note.* Flat tori of growing size: `Rl` the static `ℝⁿ` flow, `c' = c` the identity
chart, `e' = e`. Not vacuous: `c'`, `e'` are produced, and `0 < ρ'` keeps the ball nonempty. -/
def WeakBckwdsDevSlabLimitStaticExtensionStatement : Prop :=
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
  ∀ (c : Rl.flow.RegularChart) (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier)
    (ρ slim : ℝ) (hslim : slim ∈ c.times), slim ∈ Icc (-131 : ℝ) (-1) →
    LimitChartFlatStaticRegion c e ρ slim slim →
  ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρ →
    ∃ (c' : Rl.flow.RegularChart)
      (e' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c'.Carrier)
      (hslim' : slim ∈ c'.times),
      Icc (-131 : ℝ) (-1) ⊆ interior c'.times ∧
      LimitChartFlatStaticRegion c' e' ρ' (-131) (-1) ∧
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ',
        c'.toSpaceTime (e' w, ⟨slim, hslim'⟩) = c.toSpaceTime (e w, ⟨slim, hslim⟩)

/-! ## The glue -/

/-- **(B3) over (B3-a), (B3-b), (B3-c).** (B3-c) gives `κ`, `s∞`, `q`; (B3-b) a flat slice ball
of radius `4R + 3` with `c(e w∞, s∞) = q`; (B3-a) at `ρ = 4R + 3`, `ρ' = 4R + 2` the flat static
region over `[-131, -1]` through the same point. -/
theorem weakBckwdsDevSlabFarLimitFlatRegion_of_children
    (hS : WeakBckwdsDevSlabLimitStaticExtensionStatement.{u} E)
    (hF : WeakBckwdsDevSlabFarLimitFlatSliceStatement.{u} E)
    (hC : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitFlatRegionStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨A₀, hA⟩ := hF n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  refine ⟨A₀, fun D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim => ?_⟩
  obtain ⟨κ, hκ, slim, q, hslI, hqt, hst, hconv⟩ :=
    hC n hdim h2n Y X D ε y U ψ hrows t ht L hL D' ξ hξ hD s₀ z hs₀ hup κ₀ Rl Cr hlim
  obtain ⟨c, e, wl, hsl, hwl, hflat, hq⟩ :=
    hA D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim κ hκ slim q hslI hqt hst hconv
  obtain ⟨c', e', hsl', hint, hreg, heq⟩ :=
    hS n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim c e (4 * R + 3) slim hsl
      hslI hflat (4 * R + 2) (by linarith) (by linarith)
  have hwl' : wl ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R + 2) := by
    rw [mem_ball_zero_iff]
    linarith
  refine ⟨κ, hκ, c', e', wl, slim, hsl', hint, hslI, hwl, hreg, hst, ?_⟩
  rw [heq wl hwl', hq]
  exact hconv

/-- **(SC) over (B2), (B3-a), (B3-b), (B3-c)**, through J215's
`weakBckwdsDevStaticConeFarFlat_of_flatRegion`. -/
theorem weakBckwdsDevStaticConeFarFlat_of_farLimitChildren
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hS : WeakBckwdsDevSlabLimitStaticExtensionStatement.{u} E)
    (hF : WeakBckwdsDevSlabFarLimitFlatSliceStatement.{u} E)
    (hC : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevStaticConeFarFlatStatement.{u} E :=
  weakBckwdsDevStaticConeFarFlat_of_flatRegion hB2
    (weakBckwdsDevSlabFarLimitFlatRegion_of_children hS hF hC)

end RicciFlow.Bamler.Structure
