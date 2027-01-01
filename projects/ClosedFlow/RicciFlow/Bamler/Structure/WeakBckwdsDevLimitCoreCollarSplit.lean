/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationCollarSplit

/-! # (KC-a) the collar lower bound: split at the null core (job J721)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
l.7239–7277. Target: (KC-a) `WeakBckwdsDevLimitCoreCollarStatement`
(`WeakBckwdsDevKernelSeparationCollarSplit.lean`, J667).

**Why the children are intrinsic.** The docstring route of (KC-a) reads the cone radius `r` and
the static coordinates `y∞` of the regular part. With (F2-a) these come only as an existential
witness `(W∞, q∞, y∞)`, and the witness is not unique: `(W∞, q∞ + |y∞|², 0)` satisfies the same
Gaussian formula. A child stated for an arbitrary witness with `r = q∞^{1/2}` is false (take that
witness and a point near the axis with large `|y|`). So the children below are stated through
`ρ` (J633's `weakBckwdsDevGaussRadius`), the metric `d_s` and the **null core**
`𝒦₀ = 𝒦_s(0) = {ρ ≤ 0}` only. Their proofs use (F2-a) internally; nothing is shared.

**The choice `r₁ = 0`.** (KC-a) asks for some `r₁`; we take `r₁ = 0`, so `𝒦 = 𝒦₀`. In the
static cone `C(⊔ S¹_{θᵢ}) × ℝⁿ⁻²`, `𝒦₀ = axis ∪ {r² + |y|² ≤ 4τ|W∞|}`. Write `ρ̃ = d(·, apex)`
and `c = (528 Y)^{1/2}`; then `ρ̃ - c ≤ ρ ≤ ρ̃` on `ℛ`, `ρ = 0` off `ℛ`, and
`d_s(·, 𝒦₀) ≥ min(r, ρ̃ - c)`, so the **excess** `ρ - d_s(·, 𝒦₀) ≤ max(ρ̃ - r, c) ≤ |y| + c`.

**Children.**
* (KC-a-X) `WeakBckwdsDevLimitNullCoreExcessLipStatement`: the excess is `2`-Lipschitz up to a
  constant, `ρ(w) - d(w, 𝒦₀) ≤ max(ρ(z) - d(z, 𝒦₀), 0) + 2 d(w, z) + C`. Pure geometry of the
  limit slice (the collar: lower bounds on `d_s` by `r` and `ρ̃` through row curves crossing a
  compact level set; rows are length spaces; `ψₖ^* gₖ → g`; `|∇r| = |∇ρ̃| = 1`).
* (KC-a-Z) `WeakBckwdsDevLimitNullCoreAnchorStatement`: a point `z` of the slice with small
  excess and a bounded first moment `∫ d(z, ·) dν_{q∞; s}` (the worldline point of `q∞`:
  `|y∞(q∞)| ≤ (n - 2)^{1/2} C_y`, the Gaussian concentration of `ν_{q∞; s}`).

**Proved here.**
* `integral_sub_le_of_le_add_two_dist` (generic integration).
* `weakBckwdsDevLimitCoreCollar_of_children`: (KC-a) ⇐ (KC-a-X) + (KC-a-Z), with `r₁ = 0`,
  `B_a = 2 C₂⁺ + C₂⁺ + C₁⁺`, `A₀` from (KC-a-Z).

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, SC / SC-a / FX / WC1 / WC2 / PW-* / K′ /
D / D-K / K1 / K1-a / `LemWeakBckwdsPseudo` / `CurvBall` lemma, `Box216BridgeTransport`, spine
box, hDevWA, `d_s|ℛ = d_g`, single-circle link or time-shift invariance is used or stated.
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

/-! ## Generic integration -/

/-- **Integration of a pointwise excess bound.** If `f ≤ g + 2 d(z, ·) + C` pointwise, with
`g ≥ 0` integrable and `∫ d(z, ·) dμ ≤ M`, then `∫ f - (2M + C) ≤ ∫ g`. No integrability of
`f` is needed: if `f` is not integrable, `∫ f = 0`. -/
theorem integral_sub_le_of_le_add_two_dist {Z : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] (f g : Z → ℝ) (z : Z)
    (C M : ℝ) (hg : Integrable g μ) (hg0 : ∀ w, 0 ≤ g w)
    (hz : Integrable (fun w => dist z w) μ) (hM : ∫ w, dist z w ∂μ ≤ M) (hC : 0 ≤ C)
    (hM0 : 0 ≤ M) (hf : ∀ w, f w ≤ g w + 2 * dist z w + C) :
    (∫ w, f w ∂μ) - (2 * M + C) ≤ ∫ w, g w ∂μ := by
  have hgi : 0 ≤ ∫ w, g w ∂μ := integral_nonneg hg0
  by_cases hfi : Integrable f μ
  · have hR : Integrable (fun w => g w + 2 * dist z w + C) μ :=
      (hg.add (hz.const_mul 2)).add (integrable_const C)
    have h1 := integral_mono hfi hR hf
    have ha : ∫ w, (g w + 2 * dist z w + C) ∂μ =
        (∫ w, (g w + 2 * dist z w) ∂μ) + ∫ _w, C ∂μ :=
      integral_add (hg.add (hz.const_mul 2)) (integrable_const C)
    have hb : ∫ w, (g w + 2 * dist z w) ∂μ = (∫ w, g w ∂μ) + ∫ w, 2 * dist z w ∂μ :=
      integral_add hg (hz.const_mul 2)
    have hc : ∫ w, 2 * dist z w ∂μ = 2 * ∫ w, dist z w ∂μ := integral_const_mul 2 _
    have hd : ∫ _w : Z, C ∂μ = C := by simp
    linarith
  · rw [integral_undef hfi]
    linarith

/-! ## The children -/

variable (E) in
/-- **Child (KC-a-X): the excess over the null core is `2`-Lipschitz up to a constant**
(Bamler III, `Lem_weak_bckwds_pseudo`, l.7239–7277: the collar). Row data of (KC). There is
`C₁`, independent of the slab limit, such that along every slab limit, for the singleton point
`o` at time `0`, every `s ∈ [-132, 0]` and all `w, z` in the slice at `s`,
`ρ(w) - d_s(w, 𝒦₀) ≤ max(ρ(z) - d_s(z, 𝒦₀), 0) + 2 d_s(w, z) + C₁`, where
`ρ = ρ(o; s, ·)` and `𝒦₀ = 𝒦_s(0) = {ρ ≤ 0}`.

*Why true.* In the limit (split cone `C(⊔ S¹_{θᵢ}) × ℝⁿ⁻²`, regular part off the axis; no
single-circle link is used), (F2-a) gives on `ℛ_s`, `s < 0`, `ρ² = max(4τW∞ + ρ̃², 0)` with
`ρ̃² = q∞ + |y∞|²`, `W∞ ∈ [-Y, 0]`, `τ ≤ 132`; and `ρ = 0` off `ℛ` and at `s = 0`. So with
`c = (528 Y)^{1/2}`: `ρ̃ - c ≤ ρ ≤ ρ̃` on `ℛ`, and `𝒦₀ ⊆ axis ∪ {ρ̃ ≤ c}`, `axis ⊆ 𝒦₀`.
Collar (lower bounds on `d_s`, no `d_s|ℛ = d_g`): `d_s(w, w') ≥ r(w) - r(w')` and
`d_s(w, w') ≥ ρ̃(w) - ρ̃(w')`. A row curve from `ψₖ(w')` to `ψₖ(w)` of length below the bound
stays in a bounded `y`-range; after its last crossing of the level `{r = r(w') + δ}` (resp.
`{ρ̃ = ρ̃(w') + δ}`, at bounded `|y|`) it runs in a compact part of `ℛ`, where `ψₖ^* gₖ → g`
and `|∇r| = |∇ρ̃| = 1`; rows are length spaces. Hence `d_s(·, 𝒦₀) ≥ min(r, ρ̃ - c)`, so the
excess `ρ - d_s(·, 𝒦₀) ≤ max(ρ̃ - r, c)`, while `d_s(z, 𝒦₀) ≤ r(z)` (radial segment to the axis,
`d ≤` length) gives `ρ̃(z) - r(z) ≤ ρ(z) - d_s(z, 𝒦₀) + c`. As `ρ̃ - r` is `2`-Lipschitz,
`C₁ = 2c` works (with slack). *Size:* 200–300 (split the two collar bounds first).

*Model check.* Static `ℝⁿ` (`W = 0`): `𝒦₀ = {0}`, `ρ = d(·, 0)`, excess `0`. Static cone with
an axis: excess `≤ max(ρ̃ - r, c)`, `ρ̃ - r ≤ |y|`, `2`-Lipschitz. -/
def WeakBckwdsDevLimitNullCoreExcessLipStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ C₁ : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
  ∀ s : Rl.times, -132 ≤ (s : ℝ) →
  ∀ w z : Rl.flow.Slice s,
    weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩ -
        Metric.infDist w (weakBckwdsDevLimitCore Rl n o s 0) ≤
      max (weakBckwdsDevGaussRadius Rl n o ⟨s, z⟩ -
        Metric.infDist z (weakBckwdsDevLimitCore Rl n o s 0)) 0 + 2 * dist w z + C₁

variable (E) in
/-- **Child (KC-a-Z): an anchor with small excess and bounded first moment** (Bamler III,
`Lem_weak_bckwds_pseudo`, l.7239–7277). Data and hypotheses of (KC). For every `C_y` there are
`C₂, A₀`, independent of `D'` and of the limit, such that for the singleton point `o` at time
`0` and every `s ∈ [-132, t∞]` there is `z` in the slice at `s` with
`ρ(z) - d_s(z, 𝒦₀) ≤ C₂` and `∫ d_s(z, ·) dν_{q∞; s} ≤ C₂`.

*Why true.* Take `z` an `H_n`-centre of `ν_{q∞; s}` (or the worldline point of `q∞` at `s`
when `q∞ ∈ ℛ`): `∫ d_s(z, ·) dν_{q∞; s} ≤ 2 (132 H_n)^{1/2}` (variance bound of the limit).
In the static cone, `ρ(z) - d_s(z, 𝒦₀) ≤ ρ̃(z) - r(z) + c ≤ |y∞(z)| + c` (`d_s(z, 𝒦₀) ≤ r(z)`,
`d ≤` length; `ρ ≤ ρ̃`), and `|y∞(z)| ≤ |y∞(q∞)| + C(n, Y) ≤ (n - 2)^{1/2} C_y + C(n, Y)`: `y∞`
is static (`∂_𝔱 y∞ = 0`, (F2-a)), the limit of the row coordinates `y`, with
`|y(qₖ)| ≤ C_y`, and the mass of `ν_{q∞; s}` concentrates within `C (132 H_n)^{1/2}` of `z`
(the `y`-coordinate is read only on `ℛ`, through a regular point near `z`).
*Size:* 150–250.

*Model check.* Static `ℝⁿ`: excess `0`, `∫ |w - q| dν_{q; s} ≤ (2n · 132)^{1/2}`. Static cone:
excess at the worldline point of `q` is `≤ |y(q)| + c`. Without `|y(qₖ)| ≤ C_y` it fails
(`q` near the axis with large `|y|`), so the full data of (KC) are kept. -/
def WeakBckwdsDevLimitNullCoreAnchorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ C₂ A₀ : ℝ, ∀ D' : ℝ,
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
    ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
    ∀ (s : Rl.times) (hs : s ≤ qlim.time), -132 ≤ (s : ℝ) →
    ∃ z : Rl.flow.Slice s,
      weakBckwdsDevGaussRadius Rl n o ⟨s, z⟩ -
          Metric.infDist z (weakBckwdsDevLimitCore Rl n o s 0) ≤ C₂ ∧
        ∫ w, dist z w ∂(Rl.flow.kernel s qlim.time hs qlim.point) ≤ C₂

/-! ## The glue -/

/-- **(KC-a) over (KC-a-X) and (KC-a-Z).** Take `r₁ = 0`, `C₁` from (KC-a-X), `C₂, A₀` from
(KC-a-Z) and the anchor `z` (obtained once, per time `s`). Pointwise
`ρ(w) ≤ d_s(w, 𝒦₀) + 2 d_s(z, w) + (C₂⁺ + C₁⁺)`; integrate against `ν_{q∞; s}` with the proved
(S-1) integrability, `B_a = 2 C₂⁺ + (C₂⁺ + C₁⁺)`. -/
theorem weakBckwdsDevLimitCoreCollar_of_children
    (hX : WeakBckwdsDevLimitNullCoreExcessLipStatement.{u} E)
    (hZ : WeakBckwdsDevLimitNullCoreAnchorStatement.{u} E) :
    WeakBckwdsDevLimitCoreCollarStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨C₁, hC₁⟩ := hX n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨C₂, A₀, hC₂⟩ := hZ n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  refine ⟨0, 2 * max C₂ 0 + (max C₂ 0 + max C₁ 0), A₀, fun D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q
    qlim mlim h1 h2 h3 h4 h5 h6 h7 o ho s hs h132 => ?_⟩
  obtain ⟨z, hz1, hz2⟩ :=
    hC₂ D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim h1 h2 h3 h4 h5 h6 h7 o ho s hs h132
  obtain ⟨hiq, -⟩ := weakBckwdsDevKernelSeparationLimitIntegrable n hdim h2n Y X D ε y U ψ
    hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim qlim s hs z
  have : IsProbabilityMeasure (Rl.flow.kernel s qlim.time hs qlim.point) :=
    (Rl.flow.markov s qlim.time hs).isProbabilityMeasure qlim.point
  refine integral_sub_le_of_le_add_two_dist _ _ z _ _
    (weakBckwdsDev_integrable_infDist _ z hiq) (fun w => Metric.infDist_nonneg) hiq
    (hz2.trans (le_max_left _ _)) (by positivity) (le_max_right _ _) (fun w => ?_)
  have hw := hC₁ ξ hξ hD κ₀ Rl Cr hlim o ho s h132 w z
  have hm : max (weakBckwdsDevGaussRadius Rl n o ⟨s, z⟩ -
      Metric.infDist z (weakBckwdsDevLimitCore Rl n o s 0)) 0 ≤ max C₂ 0 :=
    max_le_max hz1 le_rfl
  rw [dist_comm] at hw
  have := le_max_left C₁ 0
  linarith

end RicciFlow.Bamler.Structure
