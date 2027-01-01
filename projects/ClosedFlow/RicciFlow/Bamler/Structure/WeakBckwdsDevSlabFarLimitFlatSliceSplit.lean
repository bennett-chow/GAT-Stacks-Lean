/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitFlatSplit

/-! # (B3-b) limits of far points carry a flat slice ball: the split (J239)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7186–7199 (`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`, `M'∞` a flat 2-dimensional cone over a circle of length
`θ = 2π e^{W∞}`, possibly minus its vertex; `y_{k} → y∞` the coordinates of the second factor)
and 7270–7277 (far points with `|y| ≤ C` have a Euclidean ball).

J230's (B3-b) `WeakBckwdsDevSlabFarLimitFlatSliceStatement` is closed here
(`weakBckwdsDevSlabFarLimitFlatSlice_of_children`) over two Bamler III obligations, split at
the limit-level notion "the slice ball `B(q, Λ)` lies in the regular part" (on the static split
cone: `q` has cone radius `≥ Λ`, i.e. distance `≥ Λ` from the axis `{o} × ℝⁿ⁻²`):

* **(b-1) Bamler III obligation** `WeakBckwdsDevSlabFarLimitRegularBallStatement`: for every
  `Λ` there is `A₀` such that limits `q` of far points (`∫ d dν ≥ A₀`, `|y| ≤ C`) have
  `B(q, Λ) ⊆ ℛ_{s∞}` (W₁ and splitting-coordinate transfer to the limit; the singular set of the
  slab limit is the axis).
* **(b-2) Bamler III obligation** `WeakBckwdsDevSlabLimitRegularBallFlatStatement`: there is
  `Λ = Λ(R, rows)` such that every point `q` of the slab limit at a time `s∞ ∈ [-131, -1]` with
  `B(q, Λ) ⊆ ℛ_{s∞}` carries a flat slice ball of radius `4R + 3` (cone geometry: the regular
  part is flat, and the developing map at cone radius `≥ Λ` is injective on `B(0, 4R + 3)`).

Glue (proved): (b-2) at `R` gives `Λ`; (b-1) at `C`, `Λ` gives `A₀`; for the far-point limit `q`,
(b-1) gives the regular ball and (b-2) the flat slice ball through `q`.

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

/-! ## Vocabulary -/

/-- **The slice ball `B(q, Λ)` lies in the regular part.** Every point of the time slice of `q`
at distance `< Λ` from `q` is a regular point of the metric flow (journal Definition 9.13). On
the static split cone `C(S¹_θ) × ℝⁿ⁻²` this says that `q` has cone radius `≥ Λ`. -/
def LimitSliceBallRegular {I : Set ℝ} {F : MetricFlow.{u} I} (q : F.SpaceTime) (Λ : ℝ) :
    Prop :=
  ∀ x : F.Slice q.time, dist q.point x < Λ → (⟨q.time, x⟩ : F.SpaceTime) ∈ F.regularPart

/-! ## (b-1) Bamler III obligation: far limit points are far from the singular set -/

variable (E) in
/-- **(b-1) Bamler III obligation: limits of far points have a regular slice ball of any given
radius** (Bamler III, `Lem_weak_bckwds_pseudo`, lines 7186–7199 and 7270–7277). Hypotheses of
(B3-b). For every `C` and `Λ` there is `A₀` such that, along every `𝔽`-limit `(κ₀, Rl, Cr)` of the
slab rows and every further subsequence `κ`, if far points (`∫ d_{s₀ₖ}(zₖ, ·) dν ≥ A₀`, `≤ D'`,
`|y(zₖ)| ≤ C`) converge within `Cr` to `q` at `s∞ = lim (s₀ₖ - Tₖ) ∈ [-131, -1]`, then the slice
ball `B(q, Λ)` lies in the regular part of the limit.

*Why true.* By lines 7186–7199 (`Thm_limit_from_almost_cone`) the regular part of the limit at
`s < 0` is `(M'∞ ∖ {o}) × ℝⁿ⁻²` (all of `ℝⁿ` if `θ = 2π`), the slice is the metric product
`M'∞ × ℝⁿ⁻²`, and `yₖ → y∞` smoothly on `ℛ`. `W₁` continuity under convergence within `Cr`
(Bamler II) and monotonicity of `W₁` along the kernels give `∫ d(q, ·) dν_{x∞; s∞} ≥ A₀ - C(n)`;
`∫ yⱼ dν_{zₖ; s} = yⱼ(zₖ) + o(1)` with `ν_q(𝒮) = 0` puts the `ℝⁿ⁻²` component of `q` in
`[-C, C]ⁿ⁻²`; and `∫ yⱼ dν_{x∞; s} = 0`, `Var(ν_{x∞; s∞}) ≤ H_n |s∞|` bound
`∫ d((o, 0), ·) dν_{x∞; s∞} ≤ C(n)`. The triangle inequality through `(o, y∞(q))` gives cone
radius `≥ A₀ - C √(n - 2) - C(n)`, so `A₀ = Λ + C √(n - 2) + C(n)` puts `B(q, Λ)` off the axis,
hence in `ℛ`. Size: 250–350 (split next: limit `W₁` bound; limit coordinate bound; axis
distance on the split cone).

*Refute note.* Flat tori of growing size: the limit is the static `ℝⁿ`, all regular, any `A₀`.
Smoothed cone rows: `θ < 2π`, far points with `|y| ≤ C` have cone radius `≥ A₀ - C - C(n)`.
The `y` bound is needed: far points along the axis converge to singular points. -/
def WeakBckwdsDevSlabFarLimitRegularBallStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C Λ : ℝ, ∃ A₀ : ℝ, ∀ D' : ℝ,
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
    LimitSliceBallRegular q Λ

/-! ## (b-2) Bamler III obligation: regular balls of the slab limit develop -/

variable (E) in
/-- **(b-2) Bamler III obligation: a large regular slice ball of the slab limit contains a flat
Euclidean ball** (Bamler III, `Lem_weak_bckwds_pseudo`, lines 7186–7199). Hypotheses of (B3-b)
on the rows. For every `R > 0` there is `Λ = Λ(R, rows)` such that, along every `𝔽`-limit
`(κ₀, Rl, Cr)` of the slab rows, every point `q` at a time `s∞ ∈ [-131, -1]` whose slice ball
`B(q, Λ)` lies in the regular part is `c(e w∞, s∞)` for a regular chart `c` and a map
`e : B(0, 4R + 3) → M'` that is smooth, injective and Euclidean for `g'_{s∞}`, with `‖w∞‖ < 1`.

*Why true.* By lines 7186–7199 the regular part of the limit at `s < 0` is
`(M'∞ ∖ {o}) × ℝⁿ⁻²`, flat, with `M'∞ = C(S¹_θ)` and `θ = 2π e^{W∞} ∈ [2π e^{-Y}, 2π]`
(`W∞ ≥ -Y` from the entropy bound of the rows, uniform over subsequences), and the slice is the
metric product, so `B(q, Λ) ⊆ ℛ` means cone radius `r(q) ≥ Λ` (if `θ < 2π`; for `θ = 2π` the
slice is `ℝⁿ`). Cut `C(S¹_θ)` along the ray opposite to `q` and develop it onto the plane sector
of angle `θ` symmetric about the ray through `q`: the Euclidean ball `B(q, ρ)` lies in the open
sector once `ρ < r(q) · sin(min(θ, π)/2)`, and the developing map is injective there. So
`Λ = (4R + 4) / sin(π e^{-Y})` works (`θ/2 ≥ π e^{-Y}`); `e` is the inverse development times
the identity of `ℝⁿ⁻²`, read in the product chart, `w∞ = 0`. Size: 200–300 (flat product
chart of `ℛ`; sector development).

*Refute note.* Flat tori of growing size: the limit is the static `ℝⁿ`, `c` the identity chart,
`e = q + ·`, `Λ` anything. Not vacuous: `c`, `e`, `w∞` are produced. -/
def WeakBckwdsDevSlabLimitRegularBallFlatStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ R : ℝ, 0 < R → ∃ Λ : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (slim : ℝ) (q : Rl.flow.SpaceTime),
    slim ∈ Icc (-131 : ℝ) (-1) → (q.time : ℝ) = slim → LimitSliceBallRegular q Λ →
    ∃ (c : Rl.flow.RegularChart)
      (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier)
      (wlim : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hslim : slim ∈ c.times),
      ‖wlim‖ < 1 ∧ LimitChartFlatStaticRegion c e (4 * R + 3) slim slim ∧
      c.toSpaceTime (e wlim, ⟨slim, hslim⟩) = q

/-! ## The glue -/

/-- **(B3-b) over (b-1) and (b-2).** (b-2) at `R` gives `Λ`; (b-1) at `C`, `Λ` gives `A₀`; the
far-point limit `q` has `B(q, Λ) ⊆ ℛ` by (b-1), hence a flat slice ball by (b-2). -/
theorem weakBckwdsDevSlabFarLimitFlatSlice_of_children
    (hReg : WeakBckwdsDevSlabFarLimitRegularBallStatement.{u} E)
    (hFlat : WeakBckwdsDevSlabLimitRegularBallFlatStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitFlatSliceStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨Λ, hΛ⟩ := hFlat n hdim h2n Y X D ε y U ψ hrows t ht L hL R hR
  obtain ⟨A₀, hA⟩ := hReg n hdim h2n Y X D ε y U ψ hrows t ht L hL C Λ
  refine ⟨A₀, fun D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim κ hκ slim q hslI hqt hst
    hconv => ?_⟩
  exact hΛ ξ hξ hD κ₀ Rl Cr hlim slim q hslI hqt
    (hA D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim κ hκ slim q hslI hqt hst hconv)

/-- **(SC) over (B2), (B3-a), (b-1), (b-2), (B3-c)**, through J230's
`weakBckwdsDevStaticConeFarFlat_of_farLimitChildren`. -/
theorem weakBckwdsDevStaticConeFarFlat_of_flatSliceChildren
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hS : WeakBckwdsDevSlabLimitStaticExtensionStatement.{u} E)
    (hReg : WeakBckwdsDevSlabFarLimitRegularBallStatement.{u} E)
    (hFlat : WeakBckwdsDevSlabLimitRegularBallFlatStatement.{u} E)
    (hC : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevStaticConeFarFlatStatement.{u} E :=
  weakBckwdsDevStaticConeFarFlat_of_farLimitChildren hB2 hS
    (weakBckwdsDevSlabFarLimitFlatSlice_of_children hReg hFlat) hC

end RicciFlow.Bamler.Structure
