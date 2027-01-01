/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeBaseKernelSeparationSlabProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitFlatBandPrime

/-! # hKSL route redesign: a collar certificate instead of a Gaussian lower bound (job J654)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199 (split cone limit), l.7219–7237 (`Cl_x_p_i_existence`), l.7239–7277
(`Cl_x_pp_no_expansion`, `eq_bounds_limit_mu`).

**Consumer analysis.** hKSL (KS-L) is used once in every hDevWA closer (J631, J639, J646's
`weakBckwdsFlatDevelopmentWA_of_bandEightLeaves`): (KS-L) gives (KS) (J593
`weakBckwdsDevStaticConeBaseKernelSeparation_of_slab`); (KS) with (PD-b) gives (KP-lo′) `∫ d_t(q, ·)
dν_{x; t} - B ≤ ∫ d_{s₀}(q, ·) dν_{x; s₀}` at every `s₀ ∈ [T - 131, t]` (J559); (KP-lo′) is applied
in `weakBckwdsDevStaticConeFarKernelPersist_of_children'` at ONE point, the `H_n`-centre `z` of
`ν_{x', T; t}`, whose base moment lies in `[A - C₀, R + C₀]`, to give (KP): `KernelFar` at `s₀` with
constant `A/2 - B`; (KP) feeds the lower-bound conclusion of (FX). So the conclusion used is a LOWER
bound on `W₁^{d_{s₀}}(ν_{q, t; s₀}, ν_{x, T; s₀})` (Kantorovich–Rubinstein witness `h`) at earlier
slices. The upper direction (S-2u) alone cannot serve: `W₁` monotonicity only bounds earlier
separations from above. The sharp coefficient `1` is not needed: (KP) has slack `2`, so a
coefficient `1/2` on the base moment would do; a coefficient `< 1/2` would not (frozen `A/2 - B`).

**Source.** The source never proves persistence over slices: it works at one time `t*` with
time-wise convergence, gets `W₁(ν_{x∞; t*}, δ_{z'∞}) ≥ A/2` and `|y∞(z'∞)|² ≤ C`, and concludes
that `z'∞` lies far out in the flat regular part. That step uses only UPPER bounds on `d` (paths
in `ℛ`) and row-level metric balls (`ν_{x'ᵢ}(B(z'ᵢ, t*, A'/4)) ≥ .8` is a row statement), plus
pseudolocality on the rows. No Gaussian lower bound on the heat kernel occurs.

**Verdict on J642.** (S-2) (J618) is not itself a sharp Gaussian bound: it is equivalent to (KS-L2).
The sharp bound came from J633's choice of the radius `ρ = weakBckwdsDevGaussRadius`, which ties
the lower bound to the kernel value `K(o; ·)`. A distance to a SET avoids this: for `V ⊆ 𝒳_s`,
`h = d_s(·, Vᶜ)` is `1`-Lipschitz for `d_s` with no knowledge of `d_s|ℛ = d_g`, and with `V`
the far part of the regular component of `q∞` (`r > r₀`) a lower bound `h ≥ r - r₀` on `V` is a
statement about `d_s`-paths LEAVING a smoothly converging region. It follows from the rows, which
are length spaces: a row curve from `ψₖ(w)` that reaches a point outside `ψₖ(V)` crosses
`{r = r₀ + δ}`, and `r ∘ ψₖ⁻¹` is `(1 + o(1))`-Lipschitz on compact subsets of `V`. No global
`d_s|ℛ = d_g` and no kernel lower bound are used. The other two inputs are kernel moments computed
on `ℛ`, upper-bound direction only.

**New child (KC)** `WeakBckwdsDevKernelSeparationLimitCollarStatement`: at every limit time
`s ∈ [-132, t∞]` there are `V ⊆ 𝒳_s` and `ϱ : 𝒳_s → ℝ` with
(a) `ϱ ≤ d_s(·, Vᶜ)` on `V` (the collar bound), (b) `∫ d_s(·, Vᶜ) dν_s ≤ B₂`, and
(c) `m̄ - B₁ ≤ ∫_V ϱ dν_{q∞; s}`, with integrability. Model: the static cone
`C(S¹_θ) × ℝⁿ⁻²` (or `ℝⁿ`), `V = {r > 0}` in the component of `q∞`, `ϱ = r`: (a) holds since `r`
is `1`-Lipschitz on the completed cone; (b) `∫ r dν_s ≤ √(2n · 132)`; (c) `r` is subharmonic on
the cone, so `∫ r dν_{q∞; s} ≥ r(q∞)`, and `m̄ ≤ r(q∞) + C_y + √(2n · 2)`. So
`B₁ = C_y + C(n)`, `B₂ = C(n)`, uniformly in `D'` and in `θ`.

**Proved here.**
* `weakBckwdsDevLimitKernelSeparates_of_collarAt`: (KC) at one time gives the separation with
  `h = d_s(·, Vᶜ)`.
* `weakBckwdsDevKernelSeparationLimitBound_of_collar`: (KS-L2) ⇐ (KC), `B = B₁ + B₂ + 1`.
* `weakBckwdsDevStaticConeBaseKernelSeparationSlab_of_collar`: (KS-L) ⇐ (KS-L1) + (KC).
* `weakBckwdsFlatDevelopmentWA_of_bandEightLeavesCollar`: J646's eight-leaf closer with hKSL
  replaced by (KS-L1) and (KC).

**Next split of (KC)** (statement-level, for fresh agents; `V`, `ϱ` produced once, from the (b-1′)
regular chart and `√q∞` of (F2-a) on the band): (KC-a) collar bound from row length spaces at one
good time (reduce `s` to a single time by the heat flow of `1`-Lipschitz functions), 250–350;
(KC-b) base moment, Gaussian form of `ν_s` on `ℛ` and radial segments, 100–150; (KC-c) far radial
moment, (S-2u) with `ϱ(q∞)` in place of `ρ` plus subharmonicity of `ϱ` on the flat static region,
200–300.

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, SC / SC-a / FX / WC1 / WC2 / PW-* / K′ / D /
D-K / K1 / K1-a / `LemWeakBckwdsPseudo` / `CurvBall` lemma, `Box216BridgeTransport`, spine box,
hDevWA, `d_s|ℛ = d_g`, single-circle link or time-shift invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The collar certificate at one limit time `s`.** A set `V ⊆ 𝒳_s` and a function `ϱ` with
`ϱ ≤ d_s(·, Vᶜ)` on `V`, `∫ d_s(·, Vᶜ) dν_s ≤ B₂` and `c ≤ ∫_V ϱ dν_{q; s}`, with the
integrability needed to compare the integrals. -/
def WeakBckwdsDevLimitCollarAt {I : Set ℝ} (R : MetricFlowPair.{u} I)
    (q : R.flow.SpaceTime) (s : R.times) (hs : s ≤ q.time) (c B₂ : ℝ) : Prop :=
  ∃ (V : Set (R.flow.Slice s)) (ϱ : R.flow.Slice s → ℝ),
    (∀ w ∈ V, ϱ w ≤ Metric.infDist w Vᶜ) ∧
    Integrable (fun w => Metric.infDist w Vᶜ) (R.flow.kernel s q.time hs q.point) ∧
    Integrable (fun w => Metric.infDist w Vᶜ)
      (R.conjugate.probability s : Measure (R.flow.Slice s)) ∧
    Integrable (V.indicator ϱ) (R.flow.kernel s q.time hs q.point) ∧
    (∫ w, Metric.infDist w Vᶜ ∂(R.conjugate.probability s : Measure (R.flow.Slice s))) ≤ B₂ ∧
    c ≤ ∫ w, V.indicator ϱ w ∂(R.flow.kernel s q.time hs q.point)

/-- **The collar certificate separates.** With `h = d_s(·, Vᶜ)` (`1`-Lipschitz for `d_s`):
`∫ h dν_{q; s} ≥ ∫_V ϱ dν_{q; s} ≥ c` and `∫ h dν_s ≤ B₂`. -/
theorem weakBckwdsDevLimitKernelSeparates_of_collarAt {I : Set ℝ} {R : MetricFlowPair.{u} I}
    {q : R.flow.SpaceTime} {s : R.times} {hs : s ≤ q.time} {c B₂ : ℝ}
    (hC : WeakBckwdsDevLimitCollarAt R q s hs c B₂) (c' : ℝ) (hc' : c' < c - B₂) :
    WeakBckwdsDevLimitKernelSeparates R q s hs c' := by
  obtain ⟨V, ϱ, hcol, hiq, his, hϱi, hB, hc⟩ := hC
  refine ⟨fun w => Metric.infDist w Vᶜ, Metric.lipschitz_infDist_pt Vᶜ, hiq, his, ?_⟩
  have hmono : (∫ w, V.indicator ϱ w ∂(R.flow.kernel s q.time hs q.point)) ≤
      ∫ w, Metric.infDist w Vᶜ ∂(R.flow.kernel s q.time hs q.point) := by
    refine integral_mono hϱi hiq fun w => ?_
    by_cases hw : w ∈ V
    · rw [Set.indicator_of_mem hw]
      exact hcol w hw
    · rw [Set.indicator_of_notMem hw]
      exact Metric.infDist_nonneg
  linarith

variable (E) in
/-- **Child (KC): the collar certificate along slab limits** (Bamler III, `Lem_weak_bckwds_pseudo`,
l.7186–7199, 7239–7277). Data and hypotheses of (KS-L2)
`WeakBckwdsDevKernelSeparationLimitBoundStatement`. For every `C_y` there are `B₁, B₂, A₀`,
independent of `D'` and of the limit, such that at every limit time `s ∈ [-132, t∞]` the collar
certificate `WeakBckwdsDevLimitCollarAt Rl q∞ s hs (m̄ - B₁) B₂` holds.

*Why true.* In the limit, (b-1′) and the `ℛ`-level cone structure put `q∞` in the regular
component `C(S¹_{θ₁}) × ℝⁿ⁻²` (minus the axis) with cone radius `r(q∞) ≥ Λ`. Take `V` = the part
`r > r₀` of that component at time `s`, `ϱ = r - r₀`. (a) Collar: a `d_s`-near point outside `V`
would give row curves of length `< r - r₀` from `ψₖ(w)` leaving `ψₖ(V)`; they cross
`{r = r₀ + δ}` inside a compact part of `V`, where `ψₖ^* gₖ → g` and `|∇r| = 1`; rows are length
spaces. (b) `d_s(w, Vᶜ) ≤ r(w) - r₀ + δ` by the radial segment in `ℛ` (`d_s ≤` length), and the
Gaussian form of `ν_s` on `ℛ` ((F2-a), `ν_s(𝒮_s) = 0`) bounds `∫ r dν_s`. (c) Upper bound
`m̄ ≤ r(q∞) + C_y + C` (rows and `ℛ` paths, as (S-2u)); `r` is subharmonic on the flat static
cone region and `ν_{q∞; s}` stays near the worldline of `q∞` (pole drift), so
`∫_V ϱ dν_{q∞; s} ≥ r(q∞) - r₀ - C`. No `d_s|ℛ = d_g`, no lower bound on the heat kernel.
*Size:* 550–800 in total; split (KC-a) / (KC-b) / (KC-c) (module docstring).

*Refute note.* Flat tori of growing size: `Rl` is the static `ℝⁿ`, `V = ℝⁿ \ ({0} × ℝⁿ⁻²)`,
`ϱ = |v₁₂|` (distance to that axis); (a) is equality, (b) `∫ |v₁₂| dν_s ≤ √(4 · 132)`,
(c) `∫ |v₁₂| dν_{q∞; s} ≥ |q∞,₁₂| ≥ m̄ - C_y - √(4n)`. -/
def WeakBckwdsDevKernelSeparationLimitCollarStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ B₁ B₂ A₀ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ (q : ∀ k, (X (L.subsequence (ξ (κ₀ (κ k))))).data.M) (qlim : Rl.flow.SpaceTime) (mlim : ℝ),
    (∀ k, A₀ ≤ weakBckwdsDevBaseMoment (X (L.subsequence (ξ (κ₀ (κ k)))))
      (t (L.subsequence (ξ (κ₀ (κ k))))) (q k)) →
    (∀ k, weakBckwdsDevBaseMoment (X (L.subsequence (ξ (κ₀ (κ k)))))
      (t (L.subsequence (ξ (κ₀ (κ k))))) (q k) ≤ D') →
    (∀ k j, |y (L.subsequence (ξ (κ₀ (κ k)))) j (t (L.subsequence (ξ (κ₀ (κ k))))) (q k)| ≤
      Cy) →
    (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    Tendsto (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) -
      (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop (𝓝 (qlim.time : ℝ)) →
    CentredLimitPointsConverge Cr κ
      (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      q qlim →
    Tendsto (fun k => weakBckwdsDevBaseMoment (X (L.subsequence (ξ (κ₀ (κ k)))))
      (t (L.subsequence (ξ (κ₀ (κ k))))) (q k)) atTop (𝓝 mlim) →
    ∀ (s : Rl.times) (hs : s ≤ qlim.time), -132 ≤ (s : ℝ) →
      WeakBckwdsDevLimitCollarAt Rl qlim s hs (mlim - B₁) B₂

/-- **(KS-L2) over (KC).** Take `B₁, B₂, A₀` from (KC) and `B = B₁ + B₂ + 1`; at each limit
time the collar certificate gives the separation with `h = d_s(·, Vᶜ)`. -/
theorem weakBckwdsDevKernelSeparationLimitBound_of_collar
    (hKC : WeakBckwdsDevKernelSeparationLimitCollarStatement.{u} E) :
    WeakBckwdsDevKernelSeparationLimitBoundStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨B₁, B₂, A₀, hK⟩ := hKC n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  refine ⟨B₁ + B₂ + 1, A₀, fun D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim h1 h2 h3 h4 h5 h6 h7
    s hs h132 => ?_⟩
  exact weakBckwdsDevLimitKernelSeparates_of_collarAt
    (hK D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim h1 h2 h3 h4 h5 h6 h7 s hs h132) _
    (by linarith)

/-- **(KS-L) over (KS-L1) and (KC)**: J604's glue with (KS-L2) from (KC). -/
theorem weakBckwdsDevStaticConeBaseKernelSeparationSlab_of_collar
    (hP : WeakBckwdsDevKernelSeparationSlabPassageStatement.{u} E)
    (hKC : WeakBckwdsDevKernelSeparationLimitCollarStatement.{u} E) :
    WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E :=
  weakBckwdsDevStaticConeBaseKernelSeparationSlab_of_children hP
    (weakBckwdsDevKernelSeparationLimitBound_of_collar hKC)

/-- **hDevWA over nine leaves**: J646's `weakBckwdsFlatDevelopmentWA_of_bandEightLeaves` with
hKSL replaced by (KS-L1) and (KC). Open binders: hB2, hsv_band, hFS (b-1′), (BM-Q), (BM-L),
(BM-F), hB3c, (KS-L1), (KC). -/
theorem weakBckwdsFlatDevelopmentWA_of_bandEightLeavesCollar
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hQ : WeakBckwdsDevSlabChartRadialBandStatement.{u} E)
    (hL : WeakBckwdsDevSlabChartRadialEikonalStatement.{u} E)
    (hF : WeakBckwdsDevSlabFarRowRadialFloorStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hP : WeakBckwdsDevKernelSeparationSlabPassageStatement.{u} E)
    (hKC : WeakBckwdsDevKernelSeparationLimitCollarStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_bandEightLeaves hB2 hsb hFS hQ hL hF hB3c
    (weakBckwdsDevStaticConeBaseKernelSeparationSlab_of_collar hP hKC)

end RicciFlow.Bamler.Structure
