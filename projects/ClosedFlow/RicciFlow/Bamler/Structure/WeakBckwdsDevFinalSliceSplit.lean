/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevEvolvedChartsSplit
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartMetricChildren
import RicciFlow.Bamler.Structure.ClosedPastThreeSplitRegularityNoExtension
import RicciFlow.Analysis.Calculus.CInfConvergenceOfBounds
import RicciFlow.Bamler.Structure.ConeLimitRadialChartDensity
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalSliceHamiltonEndpoint

/-! # Child (B2) of the evolved charts, split: the final-time metrics converge on `V`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7293–7296 ("by Shi's estimates … the metrics `g_{Tᵢ}` pulled back … converge smoothly").
The frozen statement is `WeakBckwdsDevFinalSliceConvergesStatement`
(`WeakBckwdsDevEvolvedChartsSplit.lean`).

In an atlas chart `c` of the limit put `W = c.target ∩ c⁻¹(V)` and
`fⱼ(z, a, b) = g_{Tᵢ}(d(chartⱼ ∘ c⁻¹)_z a, d(chartⱼ ∘ c⁻¹)_z b)`, `i = L.subsequence (ξ j)`.
The convergence `fⱼ → g∞` in every `C^p` on compacta of `W × ℝⁿ × ℝⁿ` follows from
Arzelà–Ascoli and uniqueness of limits (`mapCInfConvergenceOnCompacts_of_bounds`) and three
facts on `W × ℝⁿ × ℝⁿ`:

* (B2-S) `weakBckwdsDevFinalSlice_eventually_contDiffAt` (proved): `fⱼ` is eventually smooth,
  since `Tᵢ` is a regular time, `closure V` is eventually in the chart domain and `c⁻¹` is
  smooth on `c.target`;
* (B2-P) `weakBckwdsDevFinalSlice_tendsto` (proved): `fⱼ → g∞` pointwise, from the drift (B1)
  `(1 ± λ)`-comparing `g_{Tᵢ}` with `g_{tᵢ}` and the order-`0` window convergence at `tᵢ`,
  by polarization;
* (B2-B) `WeakBckwdsDevFinalSliceBoundsStatement`: every derivative of `fⱼ` is eventually
  bounded on compacta. Proved over (B2-B1) `WeakBckwdsDevFinalSliceTensorStatement` (bounds
  of the chart tensor `z ↦ fⱼ(z, ·, ·)`) by Leibniz in the vector slots
  (`weakBckwdsDevFinalSliceBounds_of_tensor`); (B2-B1) is proved over the two open children
  (B2-Shi) `WeakBckwdsDevFinalSliceShiStatement` (Shi's local estimates on `[tᵢ + θ, Tᵢ]`) and
  (B2-Ham) `WeakBckwdsDevFinalSliceHamiltonStatement` (Hamilton's coordinate lemma up to the
  final time; its analytic core `hamiltonChartSpatial_endpointWindow` is proved).

`weakBckwdsDevFinalSliceConverges_of_bounds` proves the frozen statement over (B2-B), and
`weakBckwdsDevFinalSliceConverges_of_shi_hamilton` over (B2-Shi) and (B2-Ham).

**Refute notes.** (1) The statement is pointwise-local in the chart: the `C^p` norms in
`MapCPConvergenceOn` are taken at points of `K`, where `fⱼ` is determined by `chartⱼ` near
`c⁻¹(K) ⊆ V`; nothing off `closure V` enters. (2) The final time `Tᵢ` is the right end of the
regular slab `[kernelStartᵢ, Tᵢ]`; no regularity beyond `Tᵢ` is assumed, which is why the
derivative bounds (B2-B) need Hamilton's lemma on windows *closed* at `Tᵢ`, with a varying
offset `Tᵢ - tᵢ ∈ [1, 2]` from the window of convergence. (3) Static flat rows: `fⱼ = g∞`
eventually, all children trivially true. No forbidden hypothesis is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The open child (B2-B) -/

variable (E) in
/-- **Child (B2-B): uniform derivative bounds of the final-time coefficients.** Under the
hypotheses of (B2), in every atlas chart `c` of the limit, on every compact `Q` of
`(c.target ∩ c⁻¹(V)) × ℝⁿ × ℝⁿ`, every derivative of
`fⱼ(z, a, b) = g_{Tᵢ}(d(chartⱼ ∘ c⁻¹)_z a, d(chartⱼ ∘ c⁻¹)_z b)` is eventually bounded.

*Why true* (Bamler III, lines 7293–7296). By bilinearity it suffices to take
`Q ⊆ K × B̄(0, 1) × B̄(0, 1)` with `K ⊆ c.target ∩ c⁻¹(V)` compact. Fix an open `U ⊇ K` with
compact closure in `c.target ∩ c⁻¹(V)` and `θ > 0` below the window `η(closure U)` of
`metric_converges`.
(a) *Shi.* At `s = tᵢ + θ/2` the coefficients converge in `C^∞` on `closure U`; so
`Φⱼ = chartⱼ ∘ c⁻¹` is a uniformly elliptic immersion there and (ball capture, as in
`CentredPastChartBallStatement`) time-`(tᵢ + θ/2)` balls of a fixed radius `ρ` about
`Φⱼ(K)` lie in `Φⱼ(U)`. By the drift (B1) on `closure V` these balls stay inside `Φⱼ(U)` at
all times of `[tᵢ, Tᵢ]`, where `|Rm| ≤ 1` (`SlabSmall`). Shi's local estimate
(`localInteriorShi`) gives `|∇^m Rm| ≤ C_m(n, ρ, θ)` at `Φⱼ(K) × [tᵢ + θ, Tᵢ]`.
(b) *Hamilton.* The jets of `Φⱼ^* g` at `tᵢ + θ` are bounded and elliptic (window
convergence); `∂ₛ ∂^k g = -2 ∂^k Ric` and the bounds (a) give, by Grönwall forward on
`[tᵢ + θ, Tᵢ]` (length `≤ 2`), bounds of every `∂^k g` at `Tᵢ`, as in
`hamiltonChartMetric_closedWindow`, but with the right end `Tᵢ` of the window varying with
`i` and no flow beyond it (one-sided derivative at `Tᵢ`).

*Refute note.* Not vacuous: neither the window convergence (at `tᵢ ± η`, `η` small) nor the
`C⁰` drift controls derivatives at `Tᵢ`. -/
def WeakBckwdsDevFinalSliceBoundsStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ ξ : ℕ → ℕ, StrictMono ξ →
  ∀ V : Set L.Limit, IsOpen V → IsCompact (closure V) →
    WeakBckwdsDevSlabSmall L ξ (closure V) → WeakBckwdsDevSlabDrift L ξ (closure V) →
    ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit,
    ∀ Q ⊆ (c.target ∩ c.symm ⁻¹' V) ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
    IsCompact Q → ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ q ∈ Q,
      ‖iteratedFDeriv ℝ r (fun q => rowMetricCoord
        (X (L.subsequence (ξ j))).data.S.base.metric (X (L.subsequence (ξ j))).time
        (L.chart (ξ j)) c (0, q)) q‖ ≤ C

/-! ## The split of (B2-B) -/

variable (E) in
/-- **Child (B2-B1): bounds of the final-time chart tensor.** Under the hypotheses of (B2), in
every atlas chart `c`, on every compact `K ⊆ c.target ∩ c⁻¹(V)`, every spatial derivative of
the coefficient tensor `z ↦ (chartⱼ ∘ c⁻¹)^* g_{Tᵢ}` at `z` is eventually bounded.

*Why true.* Children (B2-Shi) and (B2-Ham) below; see `weakBckwdsDevFinalSliceTensor_of_shi`.
(B2-B) follows by Leibniz in the two vector slots (`weakBckwdsDevFinalSliceBounds_of_tensor`).
-/
def WeakBckwdsDevFinalSliceTensorStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ ξ : ℕ → ℕ, StrictMono ξ →
  ∀ V : Set L.Limit, IsOpen V → IsCompact (closure V) →
    WeakBckwdsDevSlabSmall L ξ (closure V) → WeakBckwdsDevSlabDrift L ξ (closure V) →
    ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit, ∀ K ⊆ c.target ∩ c.symm ⁻¹' V,
    IsCompact K → ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ r (fun z' => chartMetricTensorFamily
        (X (L.subsequence (ξ j))).data.S.base.metric (X (L.subsequence (ξ j))).time
        (L.chart (ξ j) ∘ c.symm) (0, z')) z‖ ≤ C

/-- Uniform bounds of every `|∇^m Rm|` on the late slab `[tᵢ + θ, Tᵢ]` at the chart images of
`K`, eventually in `j`, `i = L.subsequence (ξ j)`. -/
def WeakBckwdsDevLateSlabShiBounds {n k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}
    (L : SplitConeLimitGen n k m X y t) (ξ : ℕ → ℕ) (K : Set L.Limit) (θ : ℝ) : Prop :=
  ∀ p : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ w ∈ K,
    ∀ s ∈ Icc (t (L.subsequence (ξ j)) + θ) (X (L.subsequence (ξ j))).time,
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) (X (L.subsequence (ξ j))).data.S p s
        (L.chart (ξ j) w)) ≤ C

variable (E) in
/-- **Child (B2-Shi): Shi's local estimates on the late slab** (Bamler III, lines 7293–7295;
Shi, JDG 30 (1989); Chow–Lu–Ni, Thm 14.16). Under the hypotheses of (B2), for every compact
`K ⊆ V` and `θ > 0` every `|∇^p Rm|` is eventually uniformly bounded on `[tᵢ + θ, Tᵢ]` at the
chart images of `K`.

*Why true.* `K` has a `g∞`-neighbourhood `K'` with `closure K' ⊆ V` compact. The order-`0`
window convergence at `tᵢ` makes `chartⱼ` an almost isometry near `closure K'`, so
time-`tᵢ` balls of a fixed radius `2ρ` about `chartⱼ(K)` lie in `chartⱼ(K')`
(`CentredPastChartBallStatement`'s capture). `SlabSmall` gives `|Rm| ≤ 1` on
`chartⱼ(closure V) × [tᵢ, Tᵢ]`, so by `ricciFlow_pointwise_log_drift` the metrics `g_σ`,
`σ ∈ [tᵢ, Tᵢ]`, are `e^{±8n}`-comparable to `g_{tᵢ}` on `chartⱼ(closure V)`; hence the
time-`σ` balls of radius `ρ' = e^{-4n} ρ` about `chartⱼ(K)` stay in `chartⱼ(K')`, where
`|Rm| ≤ 1`. For `s ∈ [tᵢ + θ, Tᵢ]` the local interior Shi estimate (`localInteriorShi`, as in
`closedRowShiTimeLipschitz`) on `[s - θ, s]` with the time-`(s - θ)` ball of radius `ρ'` gives
`|∇^p Rm| ≤ localInteriorShiConst n p 1 ρ' θ` at `chartⱼ(w)`, `w ∈ K`. The slab
`[tᵢ - 1, Tᵢ]` is eventually regular (`kernel_start`, `window_tendsto`).

*Refute note.* `p = 0` is `SlabSmall`. The window must avoid `tᵢ`: no curvature derivative
control at `tᵢ` comes from Shi (it does come from the window convergence, but that is not
needed). -/
def WeakBckwdsDevFinalSliceShiStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ ξ : ℕ → ℕ, StrictMono ξ →
  ∀ V : Set L.Limit, IsOpen V → IsCompact (closure V) →
    WeakBckwdsDevSlabSmall L ξ (closure V) → WeakBckwdsDevSlabDrift L ξ (closure V) →
    ∀ K ⊆ V, IsCompact K → ∀ θ : ℝ, 0 < θ → WeakBckwdsDevLateSlabShiBounds L ξ K θ

variable (E) in
/-- **Child (B2-Ham): Hamilton's coordinate lemma up to the final time** (Bamler III,
lines 7295–7296; Hamilton, Amer. J. Math. 117 (1995), Lemma 2.4). Under the hypotheses of
(B2) and the late-slab Shi bounds (B2-Shi) for every compact `K ⊆ V` and `θ > 0`, the
conclusion of (B2-B1) holds.

*Why true.* Given `c` and compact `K ⊆ c.target ∩ c⁻¹(V)`, take an open `U ⊇ K` with compact
closure in `c.target ∩ c⁻¹(V)`, `η = η(closure U)` from `metric_converges` and `θ = η / 2`.
Put `Φⱼ = chartⱼ ∘ c⁻¹`, `sⱼ = tᵢ`, window `[θ, Tᵢ - tᵢ]`. The base data at `σ = θ`: the
`C^∞` window convergence bounds every spatial derivative of `Φⱼ^* g(tᵢ + θ)` on `closure U`
and gives ellipticity `≥ λ₀ > 0` (the limit is positive definite on the compact
`closure U`), hence injectivity of `dΦⱼ` on `U`. The curvature bounds on `[θ, Tᵢ - tᵢ]` at
`Φⱼ(K)` are (B2-Shi) for `c⁻¹(K)` and `θ`. Grönwall forward for `∂_σ ∂^k g = -2 ∂^k Ric`
with the coordinate Ricci growth estimate (the proof of `hamiltonChartSpatial_closedWindow`)
bounds every `∂^k g` on `[θ, Tᵢ - tᵢ] × K`, uniformly since `Tᵢ - tᵢ ≤ 2`: this is
`RicciFlow.Analysis.Heat.HamiltonChart.hamiltonChartSpatial_endpointWindow` (proved, in
`WeakBckwdsDevFinalSliceHamiltonEndpoint.lean`) with `sᵢ = tᵢ`, `a = θ`, `a' = -1/2`,
`bᵢ = Tᵢ - tᵢ ≤ 2 = B`, `b'ᵢ = bᵢ + δᵢ`; its ellipticity input on `[θ, bᵢ] × K` comes from
`chartMetric_lower_forward` and the order-`0` Shi bound, and `curvDerivNorm` is the square
root of `nablaKRm04NormSqIntrinsic` up to the bridge of
`IteratedCovariantDerivativeBridge`. What remains is this context assembly (estimated
≈ 250 lines).

*Refute note.* `hamiltonChartSpatial_closedWindow` itself does not apply: it needs the flow
beyond the right end of a window fixed in `i`; here the right end `Tᵢ - tᵢ ∈ [1, 2]` varies
and no time beyond `Tᵢ` is regular in general. Its proof does apply, with the per-`i` open
window `(tᵢ - 1, Tᵢ + δᵢ)` (`Tᵢ` is regular and the regular set is open), since the
Grönwall constant only uses the uniform data. -/
def WeakBckwdsDevFinalSliceHamiltonStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ ξ : ℕ → ℕ, StrictMono ξ →
  ∀ V : Set L.Limit, IsOpen V → IsCompact (closure V) →
    WeakBckwdsDevSlabSmall L ξ (closure V) → WeakBckwdsDevSlabDrift L ξ (closure V) →
    (∀ K ⊆ V, IsCompact K → ∀ θ : ℝ, 0 < θ → WeakBckwdsDevLateSlabShiBounds L ξ K θ) →
    ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit, ∀ K ⊆ c.target ∩ c.symm ⁻¹' V,
    IsCompact K → ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ r (fun z' => chartMetricTensorFamily
        (X (L.subsequence (ξ j))).data.S.base.metric (X (L.subsequence (ξ j))).time
        (L.chart (ξ j) ∘ c.symm) (0, z')) z‖ ≤ C

/-- **(B2-B1) over (B2-Shi) and (B2-Ham).** -/
theorem weakBckwdsDevFinalSliceTensor_of_shi
    (hS : WeakBckwdsDevFinalSliceShiStatement.{u} E)
    (hH : WeakBckwdsDevFinalSliceHamiltonStatement.{u} E) :
    WeakBckwdsDevFinalSliceTensorStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L ξ hξ V hVo hcl hslab hdrift
  exact hH n hdim h2n Y X D ε y U ψ hrows t ht L ξ hξ V hVo hcl hslab hdrift
    (hS n hdim h2n Y X D ε y U ψ hrows t ht L ξ hξ V hVo hcl hslab hdrift)

/-! ## Leibniz in the vector slots -/

/-- **Vector slots.** If `Hⱼ : ℝⁿ → Bil(ℝⁿ)` is eventually smooth on an open `W` and every
derivative of `Hⱼ` is eventually bounded on a compact `K ⊆ W`, then every derivative of
`(z, a, b) ↦ Hⱼ(z) a b` is eventually bounded on `K × B̄(0, R) × B̄(0, R)`. -/
theorem weakBckwdsDevFinalSlice_slot_bound {n : ℕ} {W K : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) (R : ℝ)
    (H : ℕ → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (hH : ∀ᶠ j in atTop, ContDiffOn ℝ ∞ (H j) W)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ k (H j) z‖ ≤ C)
    (r : ℕ) : ∃ C : ℝ, ∀ᶠ j in atTop, ∀ q ∈ K ×ˢ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
      ‖iteratedFDeriv ℝ r (fun q => H j q.1 q.2.1 q.2.2) q‖ ≤ C := by
  set Q : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) := K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) with hQdef
  have hQ : IsCompact Q := hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let pr : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.fst ℝ _ _
  let p3 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let p4 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hQW : ∀ x ∈ Q, pr x ∈ W := fun x hx => hKW hx.1
  choose C hC using hb
  obtain ⟨Cm, hCm0, hCm⟩ := exists_nonneg_bound_le r C
  choose D3 hD3 using fun j : ℕ => hQ.exists_bound_of_continuousOn
    ((p3.contDiff (n := ∞)).continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast le_top)).continuousOn
  choose D4 hD4 using fun j : ℕ => hQ.exists_bound_of_continuousOn
    ((p4.contDiff (n := ∞)).continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast le_top)).continuousOn
  obtain ⟨D3m, hD3m0, hD3m⟩ := exists_nonneg_bound_le r D3
  obtain ⟨D4m, hD4m0, hD4m⟩ := exists_nonneg_bound_le r D4
  set Kpr : ℝ := max 1 ‖pr‖ ^ r with hKpr
  have hK0 : 0 ≤ Kpr := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hev : ∀ᶠ j in atTop, ∀ k ∈ Finset.range (r + 1), ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (H j) z‖ ≤ C k :=
    (Filter.eventually_all_finset _).2 fun k _ => hC k
  set C1 : ℝ := Cm * Kpr with hC1
  have hC10 : 0 ≤ C1 := mul_nonneg hCm0 hK0
  set C2 : ℝ := ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖ * (2 ^ r * (C1 * D3m)) with hC2
  have hC20 : 0 ≤ C2 :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg hC10 hD3m0))
  refine ⟨‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖ *
    (2 ^ r * (C2 * D4m)), ?_⟩
  filter_upwards [hev, hH] with j hi hHS x hx
  have hW' : IsOpen (pr ⁻¹' W) := hW.preimage pr.continuous
  have hQW' : Q ⊆ pr ⁻¹' W := fun x hx => hQW x hx
  have hHpr : ContDiffOn ℝ ∞ (H j ∘ pr) (pr ⁻¹' W) :=
    hHS.comp pr.contDiff.contDiffOn (fun y hy => hy)
  have hb1 : ∀ k ≤ r, ∀ x ∈ Q, ‖iteratedFDeriv ℝ k (H j ∘ pr) x‖ ≤ C1 := by
    intro k hk x hx
    refine (chartMetric_norm_iteratedFDeriv_comp_clm_le hW hHS pr (hQW x hx) k).trans ?_
    refine mul_le_mul ?_ ?_ (pow_nonneg (norm_nonneg _) _) hCm0
    · exact (hi k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) (pr x) hx.1).trans
        (hCm k hk)
    · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) k).trans
        (pow_le_pow_right₀ (le_max_left _ _) hk)
  have hb3 : ∀ k ≤ r, ∀ x ∈ Q, ‖iteratedFDeriv ℝ k p3 x‖ ≤ D3m :=
    fun k hk x hx => (hD3 k x hx).trans (hD3m k hk)
  have hb4 : ∀ k ≤ r, ∀ x ∈ Q, ‖iteratedFDeriv ℝ k p4 x‖ ≤ D4m :=
    fun k hk x hx => (hD4 k x hx).trans (hD4m k hk)
  have hA' := norm_iteratedFDeriv_apply_le hW' hHpr p3.contDiff.contDiffOn hQW' hb1 hb3 hC10
    hD3m0
  have hAs : ContDiffOn ℝ ∞ (fun y => (H j ∘ pr) y (p3 y)) (pr ⁻¹' W) :=
    hHpr.clm_apply p3.contDiff.contDiffOn
  have hF := norm_iteratedFDeriv_apply_le hW' hAs p4.contDiff.contDiffOn hQW' hA' hb4 hC20
    hD4m0
  exact hF r le_rfl x hx

open DifferentialGeometry.Geometry in
/-- The chart tensor of a row metric at a regular time is smooth where the chart is. -/
theorem ClosedUnitRicciSource.chartMetricTensorFamily_contDiffAt_of_regular {n : ℕ}
    (X : ClosedUnitRicciSource.{u} E) {s : ℝ} (hs : s ∈ X.domain.regular)
    (Φ : EuclideanSpace ℝ (Fin n) → X.data.M) {z : EuclideanSpace ℝ (Fin n)}
    (hΦ : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ Φ z) :
    ContDiffAt ℝ ∞ (fun z' => chartMetricTensorFamily X.data.S.base.metric s Φ (0, z')) z := by
  have hflow := isRicciFlowOn_of_isOpen_subset_regular X.data.isSolution
    X.domain.regular_isOpen subset_rfl
  have hJ : X.domain.regular ×ˢ (univ : Set X.data.M) ∈ 𝓝 (s + (0 : ℝ), Φ z) :=
    prod_mem_nhds (X.domain.regular_isOpen.mem_nhds (by rwa [add_zero])) univ_mem
  have hH := chartMetricTensorFamily_contDiffAt X.data.S.base.metric s Φ
    ((0 : ℝ), z) (hflow.metric_local_extension.contMDiffOn.contMDiffAt hJ) hΦ
  exact hH.comp z (contDiffAt_const.prodMk contDiffAt_id)

/-- **(B2-B) over (B2-B1)**: Leibniz in the two vector slots. A compact
`Q ⊆ (c.target ∩ c⁻¹(V)) × ℝⁿ × ℝⁿ` lies in `K × B̄(0, R) × B̄(0, R)` with `K` its first
projection; the chart tensor is eventually smooth on the open `c.target ∩ c⁻¹(V)`. -/
theorem weakBckwdsDevFinalSliceBounds_of_tensor
    (hT : WeakBckwdsDevFinalSliceTensorStatement.{u} E) :
    WeakBckwdsDevFinalSliceBoundsStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L ξ hξ V hVo hcl hslab hdrift c hc Q hQ hQc r
  set W := c.target ∩ c.symm ⁻¹' V with hWdef
  have hW : IsOpen W := c.continuousOn_symm.isOpen_inter_preimage c.open_target hVo
  have hKc : IsCompact (Prod.fst '' Q) := hQc.image continuous_fst
  have hKW : Prod.fst '' Q ⊆ W := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hQ hq).1
  obtain ⟨R, hR⟩ := hQc.isBounded.subset_closedBall 0
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hsm : ∀ᶠ j in atTop, ContDiffOn ℝ ∞ (fun z' => chartMetricTensorFamily
      (X (L.subsequence (ξ j))).data.S.base.metric (X (L.subsequence (ξ j))).time
      (L.chart (ξ j) ∘ c.symm) (0, z')) W := by
    filter_upwards [hξ.tendsto_atTop.eventually (L.exhausts _ hcl),
      hσ.eventually (hrows.eventually_slice ht)] with j hj hsl z hz
    have hreg : (X (L.subsequence (ξ j))).time ∈ (X (L.subsequence (ξ j))).domain.regular :=
      hrows.regular _ ⟨hsl.1.trans hsl.2, le_rfl⟩
    have hdom : c.symm z ∈ L.domain (ξ j) := hj (subset_closure hz.2)
    have hΦ : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart (ξ j) ∘ c.symm) z :=
      ((L.chart_smooth (ξ j)).contMDiffAt ((L.domain_open (ξ j)).mem_nhds hdom)).comp z
        (hcs.contMDiffAt (c.open_target.mem_nhds hz.1))
    exact (ClosedUnitRicciSource.chartMetricTensorFamily_contDiffAt_of_regular _ hreg _
      hΦ).contDiffWithinAt
  obtain ⟨C, hC⟩ := weakBckwdsDevFinalSlice_slot_bound hW hKc hKW R _ hsm
    (fun k => hT n hdim h2n Y X D ε y U ψ hrows t ht L ξ hξ V hVo hcl hslab hdrift c hc _
      hKW hKc k) r
  refine ⟨C, hC.mono fun j hj q hq => ?_⟩
  have hqR := hR hq
  rw [mem_closedBall_zero_iff] at hqR
  exact hj q ⟨⟨q, hq, rfl⟩, mem_closedBall_zero_iff.2 ((norm_fst_le q.2).trans
    ((norm_snd_le q).trans hqR)), mem_closedBall_zero_iff.2 ((norm_snd_le q.2).trans
    ((norm_snd_le q).trans hqR))⟩

/-! ## (B2-S): smoothness -/

open DifferentialGeometry.Geometry in
/-- The coordinate expression of a row metric is smooth at `y = (σ, z, v, w)` when `s + σ`
is a regular time and `φ ∘ c.symm` is smooth at `z` (no regularity beyond `s + σ`). -/
theorem ClosedUnitRicciSource.rowMetricCoord_contDiffAt_of_regular {n : ℕ}
    (X : ClosedUnitRicciSource.{u} E) {s : ℝ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (φ : N → X.data.M) (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)))
    {y : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hy : s + y.1 ∈ X.domain.regular)
    (hΦ : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (φ ∘ c.symm) y.2.1) :
    ContDiffAt ℝ ∞ (rowMetricCoord X.data.S.base.metric s φ c) y := by
  have hflow := isRicciFlowOn_of_isOpen_subset_regular X.data.isSolution
    X.domain.regular_isOpen subset_rfl
  have hJ : X.domain.regular ×ˢ (univ : Set X.data.M) ∈
      𝓝 (s + y.1, (φ ∘ c.symm) y.2.1) :=
    prod_mem_nhds (X.domain.regular_isOpen.mem_nhds hy) univ_mem
  have hH := chartMetricTensorFamily_contDiffAt X.data.S.base.metric s (φ ∘ c.symm)
    (y.1, y.2.1) (hflow.metric_local_extension.contMDiffOn.contMDiffAt hJ) hΦ
  have hpr : ContDiffAt ℝ ∞ (fun y : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (y.1, y.2.1)) y :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
  exact ((hH.comp y hpr).clm_apply
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt

/-- **(B2-S)** Under the row hypotheses, the final-time coefficients `fⱼ` are eventually
smooth at every point of `(c.target ∩ c⁻¹(V)) × ℝⁿ × ℝⁿ`: `Tᵢ` is regular, `closure V` is
eventually inside the open chart domain, where `chartⱼ` is smooth, and `c⁻¹` is smooth on
`c.target`. -/
theorem weakBckwdsDevFinalSlice_eventually_contDiffAt {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (hrows : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (ht : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    {V : Set L.Limit} (hcl : IsCompact (closure V))
    {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit) :
    ∀ᶠ j in atTop, ∀ q ∈ (c.target ∩ c.symm ⁻¹' V) ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      ContDiffAt ℝ ∞ (fun q => rowMetricCoord
        (X (L.subsequence (ξ j))).data.S.base.metric (X (L.subsequence (ξ j))).time
        (L.chart (ξ j)) c (0, q)) q := by
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  filter_upwards [hξ.tendsto_atTop.eventually (L.exhausts _ hcl),
    hσ.eventually (hrows.eventually_slice ht)] with j hj hsl q hq
  have hreg : (X (L.subsequence (ξ j))).time + (0 : ℝ) ∈
      (X (L.subsequence (ξ j))).domain.regular := by
    rw [add_zero]
    exact hrows.regular _ ⟨hsl.1.trans hsl.2, le_rfl⟩
  have hdom : c.symm q.1 ∈ L.domain (ξ j) := hj (subset_closure hq.1.2)
  have hΦ : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart (ξ j) ∘ c.symm) q.1 :=
    ((L.chart_smooth (ξ j)).contMDiffAt ((L.domain_open (ξ j)).mem_nhds hdom)).comp q.1
      (hcs.contMDiffAt (c.open_target.mem_nhds hq.1.1))
  have h4 := ClosedUnitRicciSource.rowMetricCoord_contDiffAt_of_regular
    (X (L.subsequence (ξ j))) (L.chart (ξ j)) c (y := (0, q)) hreg hΦ
  exact h4.comp q (contDiffAt_const.prodMk contDiffAt_id)

/-! ## (B2-P): pointwise convergence -/

/-- Polarization for a symmetric bilinear form read through a linear map. -/
theorem weakBckwdsDevFinalSlice_polar {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (B : W →L[ℝ] W →L[ℝ] ℝ) (A : V →L[ℝ] W)
    (hB : ∀ x y, B x y = B y x) (a b : V) :
    B (A a) (A b) = (B (A (a + b)) (A (a + b)) - B (A (a - b)) (A (a - b))) / 4 := by
  simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply]
  rw [hB (A b) (A a)]
  ring

omit [FiniteDimensional ℝ E] in
/-- Polarization of the row metric coordinates. -/
theorem rowMetricCoord_polar {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (t₀ : ℝ) (φ : N → M)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))) (σ : ℝ)
    (z a b : EuclideanSpace ℝ (Fin m)) :
    rowMetricCoord g t₀ φ c (σ, z, a, b) = (rowMetricCoord g t₀ φ c (σ, z, a + b, a + b) -
      rowMetricCoord g t₀ φ c (σ, z, a - b, a - b)) / 4 :=
  weakBckwdsDevFinalSlice_polar ((g (t₀ + σ)).inner (φ (c.symm z)))
    (mfderiv (𝓡 m) 𝓘(ℝ, E) (φ ∘ c.symm) z) (fun x y => (g (t₀ + σ)).symm _ x y) a b

/-- Polarization of the limit metric coordinates. -/
theorem limitMetricCoord_polar {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 m) N)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))) (σ : ℝ)
    (z a b : EuclideanSpace ℝ (Fin m)) :
    limitMetricCoord g c (σ, z, a, b) = (limitMetricCoord g c (σ, z, a + b, a + b) -
      limitMetricCoord g c (σ, z, a - b, a - b)) / 4 :=
  weakBckwdsDevFinalSlice_polar (g.inner (c.symm z)) (mfderiv (𝓡 m) (𝓡 m) c.symm z)
    (fun x y => g.symm _ x y) a b

omit [FiniteDimensional ℝ E] in
/-- The row metric coordinates at `σ = 0`. -/
theorem rowMetricCoord_zero_apply {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (t₀ : ℝ) (φ : N → M)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))) (z a b : EuclideanSpace ℝ (Fin m)) :
    rowMetricCoord g t₀ φ c (0, z, a, b) = (g t₀).inner (φ (c.symm z))
      (mfderiv (𝓡 m) 𝓘(ℝ, E) (φ ∘ c.symm) z a) (mfderiv (𝓡 m) 𝓘(ℝ, E) (φ ∘ c.symm) z b) := by
  simp only [rowMetricCoord, add_zero]

/-- **(B2-P)** Under the window convergence and the drift (B1) over `closure V`, the
final-time coefficients converge pointwise on `(c.target ∩ c⁻¹(V)) × ℝⁿ × ℝⁿ`: at `(z, u, u)`
the drift gives `|fⱼ(z, u, u) - hⱼ(z, u, u)| ≤ λ hⱼ(z, u, u)` for the slice coefficients `hⱼ`
at `tᵢ`, which converge to `g∞` (order `0` of `metric_converges` at `σ = 0`, after scaling `u`
into the unit ball); polarization gives the mixed values. -/
theorem weakBckwdsDevFinalSlice_tendsto {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}
    (L : SplitConeLimitGen n k 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    {V : Set L.Limit} (hdrift : WeakBckwdsDevSlabDrift L ξ (closure V))
    {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit) :
    ∀ q ∈ (c.target ∩ c.symm ⁻¹' V) ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      Tendsto (fun j => rowMetricCoord
        (X (L.subsequence (ξ j))).data.S.base.metric (X (L.subsequence (ξ j))).time
        (L.chart (ξ j)) c (0, q)) atTop (𝓝 (limitMetricCoord L.metric c (0, q))) := by
  rintro ⟨z, a, b⟩ ⟨⟨hz, hzV⟩, -⟩
  -- the slice coefficients converge
  have hA : ∀ u : EuclideanSpace ℝ (Fin n), Tendsto (fun j => rowMetricCoord
      (X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j)))
      (L.chart (ξ j)) c (0, z, u, u)) atTop (𝓝 (limitMetricCoord L.metric c (0, z, u, u))) := by
    intro u
    obtain ⟨N, u', hN, hu', rfl⟩ : ∃ N : ℝ, ∃ u' : EuclideanSpace ℝ (Fin n), 0 < N ∧
        u' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∧ u = N • u' := by
      refine ⟨‖u‖ + 1, (‖u‖ + 1)⁻¹ • u, by positivity, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < ‖u‖ + 1)]
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
      · rw [smul_smul, mul_inv_cancel₀ (by positivity : (‖u‖ + 1 : ℝ) ≠ 0), one_smul]
    obtain ⟨η, hη, hmc⟩ := L.metric_converges c hc {z} (singleton_subset_iff.2 hz)
      isCompact_singleton
    have hmem : ((0 : ℝ), z, u', u') ∈ Icc (-η) η ×ˢ
        ({z} ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
      ⟨⟨by linarith, hη.le⟩, rfl, hu', hu'⟩
    have h1 := ((tendstoUniformlyOn_of_cPConvergence (hmc 0)).tendsto_at hmem).comp
      hξ.tendsto_atTop
    simp only [RadialChartDensity.rowMetricCoord_smul, RadialChartDensity.limitMetricCoord_smul]
    exact h1.const_mul (N * N)
  -- the final coefficients converge on the diagonal
  have hF : ∀ u : EuclideanSpace ℝ (Fin n), Tendsto (fun j => rowMetricCoord
      (X (L.subsequence (ξ j))).data.S.base.metric (X (L.subsequence (ξ j))).time
      (L.chart (ξ j)) c (0, z, u, u)) atTop (𝓝 (limitMetricCoord L.metric c (0, z, u, u))) := by
    intro u
    set G := limitMetricCoord L.metric c (0, z, u, u)
    have hdiff : Tendsto (fun j => rowMetricCoord
        (X (L.subsequence (ξ j))).data.S.base.metric (X (L.subsequence (ξ j))).time
        (L.chart (ξ j)) c (0, z, u, u) - rowMetricCoord
        (X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j)))
        (L.chart (ξ j)) c (0, z, u, u)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro e he
      set M : ℝ := |G| + 1 with hMdef
      have hM : 0 < M := by positivity
      have hAb := (hA u).eventually (gt_mem_nhds (show G < M by
        linarith [le_abs_self G]))
      set lam : ℝ := e / (2 * M) with hlam
      have hlam0 : 0 < lam := by positivity
      have hlamM : lam * M = e / 2 := by
        rw [hlam]
        field_simp
      filter_upwards [hdrift lam hlam0, hAb] with j hj hAj
      have hd := hj (c.symm z) (subset_closure hzV)
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (L.chart (ξ j) ∘ c.symm) z u)
      rw [rowMetricCoord_zero_apply] at hAj
      rw [Real.dist_eq, sub_zero, rowMetricCoord_zero_apply, rowMetricCoord_zero_apply,
        abs_lt]
      have h1 := mul_le_mul_of_nonneg_left hAj.le hlam0.le
      constructor <;> linarith [hd.1, hd.2]
    have h2 := hdiff.add (hA u)
    simp only [sub_add_cancel, zero_add] at h2
    exact h2
  refine Tendsto.congr (fun j => (rowMetricCoord_polar _ _ _ c 0 z a b).symm) ?_
  rw [limitMetricCoord_polar]
  exact ((hF (a + b)).sub (hF (a - b))).div_const 4

/-! ## The closure -/

/-- **(B2) `WeakBckwdsDevFinalSliceConvergesStatement` over (B2-B).** In a chart `c`, with
`W = c.target ∩ c⁻¹(V)` open, (B2-S), (B2-B) and (B2-P) on `W × ℝⁿ × ℝⁿ` give `C^∞`
convergence on its compacta (`mapCInfConvergenceOnCompacts_of_bounds`), in particular on
`K × B̄(0, 1) × B̄(0, 1)`. -/
theorem weakBckwdsDevFinalSliceConverges_of_bounds
    (hB : WeakBckwdsDevFinalSliceBoundsStatement.{u} E) :
    WeakBckwdsDevFinalSliceConvergesStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L ξ hξ V hVo hcl hslab hdrift c hc K hKt hK hKV p
  have hW : IsOpen (c.target ∩ c.symm ⁻¹' V) :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target hVo
  have hconv := RicciFlow.Analysis.mapCInfConvergenceOnCompacts_of_bounds
    (hW.prod isOpen_univ)
    (fun Q hQ _ => (weakBckwdsDevFinalSlice_eventually_contDiffAt hrows ht L hξ hcl hc).mono
      fun j hj q hq => hj q (hQ hq))
    (fun Q hQ hQc r => hB n hdim h2n Y X D ε y U ψ hrows t ht L ξ hξ V hVo hcl hslab hdrift
      c hc Q hQ hQc r)
    (weakBckwdsDevFinalSlice_tendsto L hξ hdrift hc)
  refine hconv _ (hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))) ?_ p
  rintro q ⟨hq1, -⟩
  exact ⟨⟨hKt hq1, hKV ⟨q.1, hq1, rfl⟩⟩, mem_univ _⟩

/-- **(B2) over (B2-Shi) and (B2-Ham).** -/
theorem weakBckwdsDevFinalSliceConverges_of_shi_hamilton
    (hS : WeakBckwdsDevFinalSliceShiStatement.{u} E)
    (hH : WeakBckwdsDevFinalSliceHamiltonStatement.{u} E) :
    WeakBckwdsDevFinalSliceConvergesStatement.{u} E :=
  weakBckwdsDevFinalSliceConverges_of_bounds
    (weakBckwdsDevFinalSliceBounds_of_tensor (weakBckwdsDevFinalSliceTensor_of_shi hS hH))

end RicciFlow.Bamler.Structure
