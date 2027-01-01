/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitRegularLevelRedesign
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarEarlyChartProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationEarlierTimeProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitRegularBallPrimeProof

/-! # hFS (b-1′) with far-ness at an earlier time: consumer analysis (job J641)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
Claims `Cl_x_p_i_existence` (lines 7213–7238) and `Cl_x_pp_no_expansion` (lines 7240–7277).

J630 split (R1a-1) into (R1a-1P), the source route with far-ness at `T - 133`, and (R1a-1T), a
new backward transfer of own-time far-ness to `T - 133`. This file checks whether the
consumers of hFS (b-1′) `WeakBckwdsDevSlabFarLimitRegularBallStatement'` can supply the early
far-ness themselves, so that (R1a-1T) is not needed.

## Consumers of (b-1′)

(b-1′) is applied in exactly one place: `weakBckwdsDevSlabFarLimitFlatSlice_of_regularBall'`
(B3-b) (`WeakBckwdsDevSlabLimitRegularLevelRedesign.lean`). Every other occurrence passes `hFS`
to that theorem. (B3-b) then feeds (B3) (`…FlatRegion_of_children`, `…_of_bandSurvival`), and
(B3) feeds (SC) `WeakBckwdsDevStaticConeFarFlatStatement` and (FP)
`WeakBckwdsDevStaticConeFarPointLimitStatement`. All of (b-1′), (B3-b), (B3), (SC) and (FP)
quantify over arbitrary row points `z` at `s₀ ∈ [T - 131, t]` with own-time far-ness
`A₀ ≤ ∫ d_{s₀}(z, ·) dν_{x, T; s₀}`. None of them carries the far point `x'` of
`Cl_x_p_i_existence`. Terminal applications, and where their far-ness comes from:

* (WC2) `weakBckwdsDevWideSlabFarChart_of_staticCone`: `z` is an `H_n`-centre of
  `ν_{x', T; T - 125}`. Own-time far-ness comes from (FX).
* (D-K) `weakBckwdsDevWideSlabCentreCurv_of_staticCone`: the centre of `ν_{x', T; T - 125}`,
  via (FX).
* (K1-a) `weakBckwdsDevFarKernelFlatBall_of_staticCone`: an `H_n`-centre of `ν_{x', T; t}`, via
  (FX).
* (FP) feeds hKPup and hKPlo′ (`WeakBckwdsFlatDevelopmentWAFiveLeaves`,
  `…BandSixLeaves`), and through them (FX). (KP-lo′) quantifies over an arbitrary `q` that is
  far at time `t`, and concludes far-ness at every `s₀ ∈ [T - 131, t]`. It is itself a backward
  transfer, and it is proved through (FP) ⇐ (B3-b) ⇐ hFS.

In every case the far-ness originates from `x'` with `WeakBckwdsDevKernelFar (X i) (t i) A x'`,
that is, at the **late** time `t ∈ [T - 2, T - 1]`. This is `Cl_x_p_i_existence` (b) at
`t* = t`, as in `WeakBckwdsDevFarPointStatement`. `T - 133 < t`, and `W₁` monotonicity
(`d_{W₁}^{g_s}` of two conjugate heat flows is nondecreasing in `s`) only moves far-ness
**forward** in time. **Verdict: no consumer, as currently stated, can supply far-ness at
`T - 133`.** (KP-lo′) cannot do so in any form, because its conclusion is the backward transfer.

## The redesign that does work: early far points

The source never transfers far-ness backward. It chooses `t*` first and builds `x'` far at
`t*`. The proof of `Cl_x_p_i_existence` (lines 7219–7237) does not depend on `t*`, except
through the `P*`-volume bound `|Sᵢ| ≤ C(A)`, and that bound is uniform for slice age `133`. So
take `t* = T - 133`: this is (1‴) `WeakBckwdsDevEarlyFarPointStatement` below. Then:

* `weakBckwdsDevKernelFar_of_earlier` (proved): far-ness at `T - 133` gives far-ness at `t`. So
  (1‴) implies the existing far-point statement (`weakBckwdsDevFarPoint_of_early`, proved), and
  every frozen consumer that takes `x'` far at `t` still applies.
* `weakBckwdsDevKernelFar_repointed_of_close` (proved): if `x'` is far at `T - 133` by `A`, and
  `∫ d_{s₀}(z, ·) dν_{x', T; s₀} ≤ C`, then `ν_{z, s₀; T - 133}` is separated from
  `ν_{x, T; T - 133}` by `A - C` in Kantorovich–Rubinstein form. Every terminal consumer above
  has such a `C`: it is an `H_n`-centre bound, or the hypothesis of (FX). So, with early `x'`,
  every `x'`-derived point carries early far-ness, as the source has it.

Threading this needs primed siblings of (FX), (KP-up), (WC1), (WC2), (D-K), (K1-a), (SC), (FP),
(B3), (B3-b) and the top closer. Each must carry `x'` early-far, or the early separation of
`z`. With early far-ness, (FX)'s lower bound becomes `W₁` monotonicity forward from `T - 133`,
and (KP-lo′) and (KS-L) drop out. This is a multi-job rewiring, not glue, so it is not done here.
(b-1‴) `WeakBckwdsDevSlabFarLimitRegularBallEarlyStatement` below is its target leaf. It is
(b-1′) with the early separation added as a hypothesis, and (b-1′) ⇒ (b-1‴) is proved. The
source route without (R1a-1T) starts here: (b-1‴) ⇐ (F-ang) + (F-reg‴) + (S-c) is proved
(`weakBckwdsDevSlabFarLimitRegularBallEarly_of_angle_of_polar`). Below (F-reg‴), only copies of
proved glue remain, ending at J630's (R1a-1P) (see the docstring of (F-reg‴)).

## Truth of (R1a-1T)

(R1a-1T) `WeakBckwdsDevSlabFarBackwardTransferStatement` is **true**: it follows from the
conclusion of `Lem_weak_bckwds_pseudo` (`W∞ = 0`; the limit is the static `ℝⁿ`). There the
early separation is `|z∞| ± C(n)`. That use is circular inside the lemma. It has **no source
counterpart**: lines 7213–7277 fix `t*` before choosing `x'ᵢ`, and transfer only forward
(line 7246, `d_{W₁}^{g_{t*}} ≤ d₀`). A non-circular proof needs one of two things. The first is
the regularity of the far limit point, which is (R-1)'s conclusion, so that route is circular.
The second is J630's row-level `q = 4τ(f - W) - |y|²` route: `Prop_inheriting_bounds` with
`e^{αf}` weights at points with `∫ d dν ≤ D'`, plus a lower Gaussian bound on bounded
`P*`-neighbourhoods for the conversion back to separation. That second route is new
mathematics, not in the paper. The difficulty is mathematical, not implementational. Since the
early-`x'` redesign avoids it entirely, the recommendation is to keep (R1a-1T) on hold.

Nothing here uses hFS beyond stating (b-1‴), and nothing uses (SC), (SC-a), (FX), (WC1), (WC2),
(PW-*), (K′), (D), (D-K), (K1), (K1-a), `LemWeakBckwdsPseudo` or the CurvBall leaves. There is
no `hstar`, no `NashRow*` input, no `hessTensorAt` and no `Box216BridgeTransport`.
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

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## (b-1‴): (b-1′) with the early separation as an extra hypothesis -/

variable (E) in
/-- **(b-1‴) far-point limits carry developed sectors, given early far-ness** (Bamler III,
`Lem_weak_bckwds_pseudo`, lines 7186–7199 and 7262–7277). This is (b-1′)
`WeakBckwdsDevSlabFarLimitRegularBallStatement'` with one extra hypothesis: the early
separation `A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ₖ zₖ` at `T - 133`, the source's
`Cl_x_p_i_existence` (b) (line 7216) at `t* = T - 133`. The own-time bounds are kept.

*Why true.* It is implied by (b-1′) (`weakBckwdsDevSlabFarLimitRegularBallEarly_of_regularBall'`).
Its intended non-circular route is the source's. Use (F-ang) and (S-c) as for (b-1′), and
(F-reg) through (R-1) and (R-1a), with (R1a-1P) `WeakBckwdsDevSlabFarEarlyChartOfEarlyFarStatement`
in place of (R1a-1). This avoids (R1a-1T).

*Refute note.* Flat tori of growing size: `dev = q + ·`, `r = Λ`, `α = π/2`. The extra
hypothesis is satisfiable: in static `ℝⁿ` the early separation is at least `|z - x|`. -/
def WeakBckwdsDevSlabFarLimitRegularBallEarlyStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ C Λ : ℝ, 0 < Λ → ∃ A₀ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k)))) →
    (∀ k, A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence (ξ k))) (s₀ k) (z k)) →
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
      (dev : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier)
      (hslim : slim ∈ c.times) (i j : Fin (Module.finrank ℝ E)) (r α : ℝ),
      i ≠ j ∧ Λ ≤ r ∧ α₀ ≤ α ∧ α ≤ Real.pi / 2 ∧
      LimitChartFlatSliceOn c dev (weakBckwdsDevSectorProduct i j r α) slim ∧
      c.toSpaceTime (dev 0, ⟨slim, hslim⟩) = q

/-- **(b-1′) ⇒ (b-1‴).** The early-separation hypothesis is dropped. -/
theorem weakBckwdsDevSlabFarLimitRegularBallEarly_of_regularBall'
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E) :
    WeakBckwdsDevSlabFarLimitRegularBallEarlyStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨α₀, hα₀, hS⟩ := hFS n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨α₀, hα₀, fun C Λ hΛ => ?_⟩
  obtain ⟨A₀, hA⟩ := hS C Λ hΛ
  exact ⟨A₀, fun D' ξ hξ hD s₀ z hs₀ hlo _ hup hy => hA D' ξ hξ hD s₀ z hs₀ hlo hup hy⟩

/-! ## (b-1‴) over (F-ang), (F-reg‴) and (S-c) -/

variable (E) in
/-- **(F-reg‴) far-point limits are static polar chart points, given early far-ness** (Bamler III,
`Cl_x_pp_no_expansion`, lines 7240–7277). This is (F-reg)
`WeakBckwdsDevSlabFarLimitConePolarChartStatement` with the extra hypothesis
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ₖ zₖ`.

*Why true, non-circularly.* Split it as (F-reg) is split: (R-1‴), that `q` is a chart point, and
the existing (R-23) cone-polar step. (R-1‴) comes from the row radius floor (R-1a‴), through the
proved Theorem 9.31(a) glue (`weakBckwdsDevSlabFarLimitChartPoint_of_rowFloor`, copied). (R-1a‴)
comes from J630's (R1a-1P) `WeakBckwdsDevSlabFarEarlyChartOfEarlyFarStatement`, whose hypothesis
is exactly this early separation, through the proved capture step of
`weakBckwdsDevSlabFarRowRadiusFloor_of_earlyChart`, copied. (R1a-1T) is not used. Size of the
remaining glue: 250–350 lines, all copies of proved glue. Do (R-1a‴) first.

*Refute note.* Flat tori of growing size, as for (F-reg). -/
def WeakBckwdsDevSlabFarLimitConePolarChartEarlyStatement : Prop :=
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
    (∀ k, A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence (ξ k))) (s₀ k) (z k)) →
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

/-- **(b-1‴) over (F-ang), (F-reg‴) and the proved (S-c).** The glue of
`weakBckwdsDevSlabFarLimitRegularBall'_of_children`, with the early hypothesis passed to
(F-reg‴). -/
theorem weakBckwdsDevSlabFarLimitRegularBallEarly_of_angle_of_polar
    (hang : WeakBckwdsDevSlabFarLimitAngleFloorStatement.{u} E)
    (hreg : WeakBckwdsDevSlabFarLimitConePolarChartEarlyStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitRegularBallEarlyStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨α₀, hα₀, hfloor⟩ := hang n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hpi := Real.pi_pos
  refine ⟨min α₀ (Real.pi / 2), lt_min hα₀ (by positivity), fun C Λ hΛ => ?_⟩
  obtain ⟨A₀, hA⟩ := hreg n hdim h2n Y X D ε y U ψ hrows t ht L hL C Λ hΛ
  refine ⟨A₀, fun D' ξ hξ hD s₀ z hs₀ hlo hearly hup hy κ₀ Rl Cr hlim κ hκ slim q hsl hqt hst
    hconv => ?_⟩
  obtain ⟨θ, c, hslim, Φ, p₀, hθ, hΦ, hΛp, hq⟩ :=
    hA D' ξ hξ hD s₀ z hs₀ hlo hearly hup hy κ₀ Rl Cr hlim κ hκ slim q hsl hqt hst hconv
  have hθ2 : α₀ ≤ θ / 2 := by
    have := hfloor ξ hξ hD κ₀ Rl Cr hlim slim hsl c hslim θ Φ hθ hΦ
    linarith
  have hN : 2 ≤ Module.finrank ℝ E := hdim ▸ h2n
  have hα : 0 < min (θ / 2) (Real.pi / 2) := lt_min (by linarith) (by positivity)
  obtain ⟨dev, i, j, hij, hflat, hdev0⟩ :=
    conePolarSectorDevelopment Rl.flow c (Module.finrank ℝ E) hN θ slim Φ hΦ p₀ Λ
      (min (θ / 2) (Real.pi / 2)) hΛ hΛp hα (min_le_left _ _) (min_le_right _ _)
  refine ⟨c, dev, hslim, i, j, Λ, min (θ / 2) (Real.pi / 2), hij, le_rfl,
    min_le_min hθ2 le_rfl, min_le_right _ _, hflat, ?_⟩
  rw [hdev0]
  exact hq

/-! ## (1‴): far points at the early time `T - 133` -/

variable (E) in
/-- **(1‴) `Cl_x_p_i_existence` at `t* = T - 133`** (Bamler III, lines 7213–7238). For every `A`
there is `R` such that for large `i` some `x'ᵢ` has (a) `d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R`,
(b) `d_{W₁}^{g_{Tᵢ - 133}}(ν_{xᵢ, Tᵢ; Tᵢ - 133}, ν_{x'ᵢ, Tᵢ; Tᵢ - 133}) ≥ A`, in
Kantorovich–Rubinstein form, and (c) `yᵢ(x'ᵢ, Tᵢ) = 0`.

*Why true.* This is the source's proof with `t* = T - 133`. Let
`Sᵢ = {x' : d_{W₁}^{g_{T-133}}(ν_{xᵢ}, ν_{x'}) ≤ A + 1}`. Then `|Sᵢ|_{Tᵢ} ≤ C(A)`, by the
`P*`-volume bound at slice age `133` (Bamler HK, `HKPstarVolBound`). `Sᵢ` contains `B(x', Tᵢ, 1)`
whenever `d_{W₁}(ν_{xᵢ}, ν_{x'}) ≤ A`, since the `W₁` distance at `T - 133` is at most
`d_{Tᵢ}`. If the claim failed along a subsequence, (v) would place about `R²` disjoint unit balls
centred on `{yᵢ = 0} ∩ B(xᵢ, Tᵢ, R)` inside `Sᵢ`. That contradicts the volume bound for
`R ≥ R(A)`. The rows are regular on `[T - D, T]` with `D → ∞`, so `T - 133` is in the window
eventually.

*Refute note.* Static flat `ℝⁿ`: `x' = x + A e₁`. Size: 150–250, the same as the existing (1).
Copy, do not cite, any proof of `WeakBckwdsDevFarPointStatement`, changing only the slice. -/
def WeakBckwdsDevEarlyFarPointStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ A : ℝ, ∃ R : ℝ, ∀ᶠ i in atTop, ∃ q : (X i).data.M,
    weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint q ≤ R ∧
    WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A q ∧ ∀ j, y i j (X i).time q = 0

/-! ## Early far-ness moves forward and to nearby points -/

/-- **Far-ness moves forward in time.** On a row whose kernel slab is regular, for
`kernelStart ≤ s' < s ≤ T`, far-ness of `q` at `s'` gives far-ness at `s` with the same `A`:
test with the re-pointed mean `u(w) = ∫ h dν_{w, s; s'}`, which is `1`-Lipschitz for `d_s`, and
use the reproduction formula. -/
theorem weakBckwdsDevKernelFar_of_earlier (X : ClosedUnitRicciSource.{u} E)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) {s' s A : ℝ} {q : X.data.M}
    (has : X.kernelStart ≤ s') (hss : s' < s) (hsT : s ≤ X.time)
    (hfar : WeakBckwdsDevKernelFar X s' A q) : WeakBckwdsDevKernelFar X s A q := by
  obtain ⟨h, hh, hA⟩ := hfar
  have hcont : Continuous h := by
    let : PseudoMetricSpace X.data.M := (X.data.S.base.metric s').toPseudoMetricSpace
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact hh a b
  refine ⟨fun w => ∫ v, h v ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel s w s'),
    weakBckwdsDev_repointedMean_lip X hreg has hss.le hsT h hh, ?_⟩
  rw [(X.isKernel.continuous_and_integral_conjugate_mean has hss hsT le_rfl h hcont q).2,
    (X.isKernel.continuous_and_integral_conjugate_mean has hss hsT le_rfl h hcont
      X.data.basepoint).2]
  exact hA

/-- **(1‴) ⇒ (1).** Early far points are far at `t`, so they serve every frozen consumer of
`WeakBckwdsDevFarPointStatement`. Eventually `D ≥ 133`, so `T - 133` lies in the regular kernel
slab, and `T - 133 < t`. -/
theorem weakBckwdsDevFarPoint_of_early (hE : WeakBckwdsDevEarlyFarPointStatement.{u} E) :
    WeakBckwdsDevFarPointStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht A
  obtain ⟨R, hR⟩ := hE n hdim h2n Y X D ε y U ψ hrows t ht A
  refine ⟨R, ?_⟩
  filter_upwards [hR, hrows.window_tendsto.eventually_ge_atTop 133] with i hi hD
  obtain ⟨q, hd, hfar, hy⟩ := hi
  have hstart := hrows.kernel_start i
  have hti := ht i
  exact ⟨q, hd, weakBckwdsDevKernelFar_of_earlier (X i) (hrows.regular i) (by linarith)
    (by linarith [hti.2]) (by linarith [hti.1]) hfar, hy⟩

/-- **Early far-ness passes to points near the far point.** On a row whose kernel slab is
regular, for `kernelStart ≤ s' < s₀ ≤ T`: if `x'` is far at `s'` by `A`, and
`∫ d_{s₀}(z, ·) dν_{x', T; s₀} ≤ C`, then some `1`-Lipschitz test for `d_{s'}` separates
`ν_{z, s₀; s'}` from `ν_{x, T; s'}` by `A - C`. Proof: the re-pointed mean `u` is
`1`-Lipschitz for `d_{s₀}`, so `∫ u dν_{x', T; s₀} ≤ u(z) + C`, and the reproduction formula
identifies `∫ u dν_{x', T; s₀}` with `∫ h dν_{x', T; s'}`. -/
theorem weakBckwdsDevKernelFar_repointed_of_close (X : ClosedUnitRicciSource.{u} E)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) {s' s₀ A C : ℝ} {x' z : X.data.M}
    (has : X.kernelStart ≤ s') (hss : s' < s₀) (hsT : s₀ ≤ X.time)
    (hfar : WeakBckwdsDevKernelFar X s' A x')
    (hclose : ∫ w, weakBckwdsDevDist X s₀ z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' s₀) ≤ C) :
    ∃ h : X.data.M → ℝ, (∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s' a b) ∧
      A - C ≤ (∫ v, h v ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z s')) -
        ∫ v, h v ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
          X.data.basepoint s') := by
  obtain ⟨h, hh, hA⟩ := hfar
  have hcont : Continuous h := by
    let : PseudoMetricSpace X.data.M := (X.data.S.base.metric s').toPseudoMetricSpace
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact hh a b
  refine ⟨h, hh, ?_⟩
  have hrep := X.isKernel.continuous_and_integral_conjugate_mean has hss hsT le_rfl h hcont x'
  have hlip := weakBckwdsDev_repointedMean_lip X hreg has hss.le hsT h hh
  have : IsProbabilityMeasure
      (conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' s₀) :=
    X.isKernel.isProbabilityMeasure_conjugate (has.trans hss.le) hsT le_rfl x'
  have hdint : Integrable (fun w => weakBckwdsDevDist X s₀ z w)
      (conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' s₀) :=
    (continuous_riemannianEDistOf_toReal (X.data.S.base.metric s₀) z
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have huint := hrep.1.integrable_of_hasCompactSupport
    (μ := conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' s₀)
    (HasCompactSupport.of_compactSpace _)
  have hle : (∫ w, (∫ v, h v ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ w s'))
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' s₀)) ≤
      ∫ w, ((∫ v, h v ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z s')) +
          weakBckwdsDevDist X s₀ z w)
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' s₀) :=
    integral_mono huint ((integrable_const _).add hdint)
      fun w => by linarith [(abs_sub_le_iff.1 (hlip z w)).2]
  rw [integral_add (integrable_const _) hdint, integral_const, probReal_univ, one_smul,
    hrep.2] at hle
  linarith

end RicciFlow.Bamler.Structure
