/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarRowRadiusFloorProof

/-! # (R1a-1) far early charts: circularity check and a non-circular split (job J630)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
Claims `Cl_x_p_i_existence` and `Cl_x_pp_no_expansion`, lines 7212–7277;
`Thm_limit_from_almost_cone` (Thm 15.80), lines 5742–5856.

Target: J620's (R1a-1) `WeakBckwdsDevSlabFarEarlyChartStatement`
(`WeakBckwdsDevSlabFarRowRadiusFloorProof.lean`).

## Verdict

The statement is true, because it follows from the conclusion of `Lem_weak_bckwds_pseudo`: the
limit is the static `ℝⁿ`, so bounded far points converge smoothly. The route in its docstring is
**circular**, and the loop is

  (R1a-1) [docstring: the far limit `z∞ ∈ ℛ_{s₀∞}`, with a Euclidean ball]
    ⇒ (R-1a) row radius floor ⇒ (R-1) [the far limit `q ∈ ℛ`] ⇒ (F-reg) ⇒ hFS.

The variance bound only places the concentration point `z∞` of `lim ν_{zₖ, s₀ₖ}` in `𝒳_{s₀∞}`.
That `z∞ ∈ ℛ` is exactly (R-1)'s conclusion. The claim "no pseudolocality is needed" relies on
the same step.

* (i) Several circles. A flat cone `C(N′)` over a finite union of circles is still flat away from
  its vertex. The far balls are Euclidean once `r sin(min(θⱼ, π)/2)` exceeds the radius. But
  `θ ≥ 2π e^{-Y}` bounds only the total length `vol N′ = 2π e^{W∞}`. A uniform per-component
  floor `θⱼ ≥ θ₀(n, Y)` has to come from the noncollapsing bound of the Thm 15.80 Claim
  (`|B(x, r̃) ∩ ℛ| ≥ c(Y) r̃ⁿ`, line 5804), not from `L.Link`. `A₀` is fixed before the
  sub-limit of the contradiction argument, so the floor must be uniform.
* (ii) The non-circular route is the source's (lines 7262–7277). Choose a **regular** point
  `z′∞ ∈ ℛ_{t*}` near the concentration point of `μ_{t*}` at an **earlier** time `t*`. Thm 15.80
  and the angle floor make a large ball about it Euclidean and relatively compact. Apply
  pseudolocality forward from `t*`, then `P*`-containment (Bamler I Cor 9.6) of the far point.
  This needs far-ness **at `t*`**, as in `Cl_x_p_i_existence` (b). (R1a-1) gives far-ness only at
  the point's own time `s₀`, and `W₁` monotonicity points the wrong way for transferring it back.
* (iii) The time window is harmless. The statement is eventual in `k`. The rows are regular on
  `[T - D, T]` with `D → ∞` (`hrows.window_tendsto`). Its children use `t* = T - 133`.

## Split

(R1a-1) ⇐ (R1a-1P) + (R1a-1T), by `weakBckwdsDevSlabFarEarlyChart_of_children`:

* **(R1a-1P)** `WeakBckwdsDevSlabFarEarlyChartOfEarlyFarStatement` has the source shape. Its
  far-ness is the kernel separation at `T - 133`
  (`weakBckwdsDevEarlyKernelSeparation`).
* **(R1a-1T)** `WeakBckwdsDevSlabFarBackwardTransferStatement` transfers own-time far-ness back
  to `T - 133`. It is the new step, and the crux.

Nothing here uses hFS (b-1′), (FP), (E12), (OA-C), (CB-*), (F-ang), (F-reg), (R-1), (R-1a),
`LemWeakBckwdsPseudo`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1), (K1-a)
or the `CurvBall` leaves. There is no `hstar`, no `NashRow*` input, no `hessTensorAt` and no
`Box216BridgeTransport`. No single-circle link is assumed.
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

/-- The kernel separation at `T - 133` of a row point `(z, s₀)` from the base point:
`∫∫ d_{T-133}(a, b) dν_{x, T; T-133}(b) dν_{z, s₀; T-133}(a)`. Up to `√Var` terms, at most
`√(H_n · 133)` each, this is `d_{W₁}^{g_{T-133}}(ν_{z, s₀; T-133}, ν_{x, T; T-133})`. This is the
quantity of `Cl_x_p_i_existence` (b), line 7216, at `t* = T - 133`. -/
def weakBckwdsDevEarlyKernelSeparation (X : ClosedUnitRicciSource.{u} E) (s₀ : ℝ)
    (z : X.data.M) : ℝ :=
  ∫ a, (∫ b, weakBckwdsDevDist X (X.time - 133) a b
      ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint
        (X.time - 133)))
    ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z (X.time - 133))

/-! ## The children -/

variable (E) in
/-- **(R1a-1P) far early charts from early far-ness** (Bamler III, `Cl_x_pp_no_expansion`,
lines 7240–7277; Thm 15.80, lines 5742–5828; Perelman 10.3; Bamler I Cor 9.6). This is (R1a-1)
with the lower bound `A₀ ≤ ∫ d_{s₀}(z, ·) dν_{x, T; s₀}` replaced by the early separation
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ z`, the source's (line 7216 (b)) form at
`t* = T - 133`. The own-time upper bound `≤ D'` (source: `d₀(xᵢ, x′ᵢ) ≤ D`) and `|y| ≤ C` are
kept.

*Why true, non-circularly* (lines 7262–7277). Argue by contradiction with `A₀(n, Y, C, η, ρ)`
fixed first. Take a sub-subsequence with an `𝔽`-limit on compact subintervals of `(-∞, 0)`. By
Thm 15.80 (`k = n - 2`), `ℛ = (M′ × ℝⁿ⁻²) × ℝ₋` is static, where `M′ ⊇ C(N′)` minus its vertex
and `N′` is a finite union of circles. Pass `ν_{zₖ, s₀ₖ}` to a conjugate heat flow `μ`. Then
`Var μ_{-133} ≤ 133 Hₙ`, the separation of `μ_{-133}` from `ν_{x∞; -133}` is `≥ A₀`, and
`∫ |y∞|² dμ_{-133} ≤ C²+ 266`. So there is a **regular** `z′∞ ∈ ℛ_{-133}` (`ℛ` has full
`μ`-measure, Bamler II) with cone radius `≥ A₀/2 - C(n, C)`. Only `d ≤` the length metric is
used. With the angle floor `θⱼ ≥ θ₀(n, Y)` (Thm 15.80 Claim, noncollapsing), the ball
`B(z′∞, A′)` is Euclidean and relatively compact in `ℛ`. Row points `z′ₖ → z′∞`
(`limitRowSmoothConvergenceAlong'`) carry almost Euclidean balls of radius `A′`. Pseudolocality
from `T - 133` (copy the proved (SC-P) argument with the window shifted) gives
`|Rm| ≤ ε′ₖ → 0` on `P(z′ₖ, T - 133; A′/2, 133)`. `P*`-containment puts `(zₖ, s₀ₖ)` there, since
`ν_{zₖ, s₀ₖ; T-133}(B(z′ₖ, A′/4)) ≥ 0.8`. The Euclidean chart about `z′ₖ`, recentred at `zₖ`,
stays `η`-controlled on `[T - 133, t] ⊇ [T - 132, t]` because `|Ric| ≤ ε′ₖ` there. This
contradicts badness. The limit point of the `zₖ` is never claimed to be regular.

*Refute note.* Static flat rows: `Φ = z + id`. Smoothed cone rows of angle `< 2π`: the tip has
separation `≤ C(n)` and is excluded. Size: 400–600; split first: (P-a) the regular early anchor
`z′∞` with its Euclidean ball, (P-b) the shifted pseudolocality, (P-c) `P*`-containment and
recentring. -/
def WeakBckwdsDevSlabFarEarlyChartOfEarlyFarStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ → ∃ A₀ : ℝ, ∀ D' : ℝ,
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ z : (X (L.subsequence k)).data.M,
      A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k)) s₀ z →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ≤ D' →
      (∀ j, |y (L.subsequence k) j s₀ z| ≤ C) →
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ 0 = (z : ModelChanged E (X (L.subsequence k)).data.M) ∧
        ∀ s ∈ Icc ((X (L.subsequence k)).time - 132) (t (L.subsequence k)),
          WideSlabChartControlled (X (L.subsequence k)) s η Φ ∧
          ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ,
            Real.sqrt (normSq0S ((X (L.subsequence k)).data.S.base.metric s) (Φ v) 4
              ((X (L.subsequence k)).data.S.base.rm04 s (Φ v))) ≤ η

variable (E) in
/-- **(R1a-1T) backward transfer of far-ness to `T - 133`** (new step; Bamler III,
`Thm_limit_from_almost_cone` identities `eq_q_infty_idenitities`, line 5750;
`Prop_inheriting_bounds` as used at line 7260). For every `C` and `A₁` there is `A₀` such
that for every `D'`, eventually along `L`, every row point `(z, s₀)` with `s₀ ∈ [T - 131, t]`,
`A₀ ≤ ∫ d_{s₀}(z, ·) dν_{x, T; s₀} ≤ D'` and `|yⱼ(s₀, z)| ≤ C` has
`A₁ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ z`.

*Why true.* Bamler III's results imply it: the limit is the static `ℝⁿ`, the
separation tends to `∫∫ |a - b| dν_{z∞; -133} dν_{0; -133} ≥ |z∞|`, and the own-time integral to
`≤ |z∞| + √(262 n)`. So `A₀ = A₁ + √(262 n) + 1`. In static flat or smoothed-cone rows the
radius `r` is subharmonic, so `∫ r dν_{z; t*} ≥ r(z)`.
*Non-circular route (row level).* Let `q = 4τ(f - W) - |y|²`, which satisfies
`□q = -4(w - W) - 2n + 2 Σ |∇yⱼ|²`, exactly `-4` on the model. Then
`∫ q dν_{z, s₀; t*} = q(z, s₀) - ∫_{t*}^{s₀} ∫ □q dν_{z; σ} dσ`. The almost-identities
`w ≈ W`, `|∇yⱼ|² ≈ 1` in `L¹(ν_x)` (selfsimilar and splitting hypotheses) pass to `ν_z` with
`e^{αf}` weights (`Prop_inheriting_bounds`). The resulting error depends on `D'`, but it is
`o(1)` as `k → ∞`, so it is absorbed in "eventually". `q(z, s₀) ≥ c·own² - C` follows from the
Gaussian upper bound on `K`. Converting `∫ q dν_{z; t*}` back to separation needs the matching
lower Gaussian bound on bounded `P*`-neighbourhoods. Do NOT use `W₁` monotonicity: it gives only
`separation ≤ own + C`.

*Refute note.* In the shrinking cylinder (not admissible here: not almost static) distances at
earlier times are larger, which is harmless. No admissible row has backward contraction at
bounded distance once `ε → 0`. Size: 300–500, crux; split first: (T-a) the `q`-evolution
identity and its `ν_z`-transfer, (T-b) `q` ↔ separation comparison. -/
def WeakBckwdsDevSlabFarBackwardTransferStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C A₁ : ℝ, ∃ A₀ : ℝ, ∀ D' : ℝ,
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ z : (X (L.subsequence k)).data.M,
      A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ≤ D' →
      (∀ j, |y (L.subsequence k) j s₀ z| ≤ C) →
      A₁ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k)) s₀ z

/-! ## The glue -/

/-- **(R1a-1) over (R1a-1P) and (R1a-1T).** (R1a-1P) at `(C, η, ρ)` gives the early threshold
`A₁`. (R1a-1T) at `(C, A₁)` gives `A₀`. For each `D'` both hold eventually. Own-time far-ness
`≥ A₀` transfers to early separation `≥ A₁`, and (R1a-1P) then gives the chart. -/
theorem weakBckwdsDevSlabFarEarlyChart_of_children
    (hP : WeakBckwdsDevSlabFarEarlyChartOfEarlyFarStatement.{u} E)
    (hT : WeakBckwdsDevSlabFarBackwardTransferStatement.{u} E) :
    WeakBckwdsDevSlabFarEarlyChartStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨A₁, h₁⟩ := hP n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨A₀, h₀⟩ := hT n hdim h2n Y X D ε y U ψ hrows t ht L hL C A₁
  refine ⟨A₀, fun D' => ?_⟩
  filter_upwards [h₁ D', h₀ D'] with k hk₁ hk₀ s₀ hs₀ z hlo hup hy
  exact hk₁ s₀ hs₀ z (hk₀ s₀ hs₀ z hlo hup hy) hup hy

/-- **(R-1a) over (R1a-1P) and (R1a-1T)**, through J620's
`weakBckwdsDevSlabFarRowRadiusFloor_of_earlyChart`. -/
theorem weakBckwdsDevSlabFarRowRadiusFloor_of_earlyFar
    (hP : WeakBckwdsDevSlabFarEarlyChartOfEarlyFarStatement.{u} E)
    (hT : WeakBckwdsDevSlabFarBackwardTransferStatement.{u} E) :
    WeakBckwdsDevSlabFarRowRadiusFloorStatement.{u} E :=
  weakBckwdsDevSlabFarRowRadiusFloor_of_earlyChart
    (weakBckwdsDevSlabFarEarlyChart_of_children hP hT)

end RicciFlow.Bamler.Structure
