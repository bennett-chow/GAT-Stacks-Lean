/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevLimitFarMomentSplit

/-! # (S-2u) the moment upper bound by the Gaussian radius: split (job J737)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
l.7182–7277 (`Cl_x_p_i_existence`, `Cl_x_pp_no_expansion`); `Thm_limit_from_almost_cone`,
l.5742–5770. Target: (S-2u) `WeakBckwdsDevKernelSeparationLimitMomentUpperStatement`
(`WeakBckwdsDevKernelSeparationLimitCentreLowerProof.lean`, J633), consumed by (KC-c) through
J731's `weakBckwdsDevLimitGaussRadiusFarMoment_of_children`.

**Split along `q∞ ∈ ℛ`.** Both children keep every binder of (S-2u), so neither reads an (F2-a)
witness (J721 trap) and both read `ρ = weakBckwdsDevGaussRadius` at the same `o` and `q∞`.
* (S-2u-a) `WeakBckwdsDevLimitFarPointRegularStatement`: for `A₀` large, the limit `q∞` of
  own-time far row points (`A₀ ≤ m̄ₖ`, `|y(qₖ)| ≤ C_y`) lies in `ℛ`.
* (S-2u-b) `WeakBckwdsDevLimitRegularMomentUpperStatement`: (S-2u) with the extra hypothesis
  `q∞ ∈ ℛ`.

**Proved here.**
* `weakBckwdsDevKernelSeparationLimitMomentUpper_of_children`: (S-2u) ⇐ (S-2u-a) + (S-2u-b),
  with `A₀ = max A₀ₐ A₀_b`.
* `weakBckwdsDevLimitFarPointRegular_of_momentUpper`,
  `weakBckwdsDevLimitRegularMomentUpper_of_momentUpper`: conversely (S-2u) implies each child
  (for (S-2u-a): `ρ = 0` off `ℛ`, so `A₀' = max A₀ (C_u + 1)` excludes `q∞ ∉ ℛ`).
* `weakBckwdsDevKernelSeparationLimitMomentUpper_iff_children`. So the split adds no strength:
  the children are true exactly when (S-2u) is.

**Over-strength check of (S-2u).** Static `ℝⁿ` (flat tori of growing size): `ρ(q) = |q|` and
`m̄ ≤ |q| + (4n)^{1/2}`. Static cone `C(⊔ S¹_{θᵢ}) × ℝⁿ⁻²`: `ρ² = 4τW + Q ≥ Q - 8Y` with
`Q^{1/2}` the cone distance to the vertex, and `m̄ ≤ Q^{1/2} + C(n, L, Y)`. The heat kernel
`regularPartHeatKernel o q∞` requires only `q∞ ∈ ℛ` and `𝔱(q∞) < 0`, not `o ∈ ℛ`, so `ρ` is not
identically `0`. No counterexample. **But note (for the coordinator):** by the converse above,
(S-2u) contains (S-2u-a), an OWN-TIME far-ness statement (`m̄ₖ` is measured at the row time
`tₖ`, while convergence of points within `Cr` is convergence of backward kernels, journal
Definition 6.10). Its natural proof transfers far-ness from `tₖ` to earlier times, the
direction of (KS) itself and of J630's (R1a-1T). The source never needs it: in
`Cl_x_p_i_existence` far-ness is built in at the earlier time `t*` as
`d_{W₁}^{g_{t*}}(ν_{xᵢ; t*}, ν_{x'ᵢ; t*}) ≥ A` (l.7232), and `d₀` is used only as an upper bound
(l.7254). So (S-2u-a) is where the difficulty of (S-2u) sits.

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, SC / SC-a / FX / WC1 / WC2 / PW-* / K′ /
D / D-K / K1 / K1-a / `LemWeakBckwdsPseudo` / `CurvBall` lemma, `Box216BridgeTransport`, spine
box, hDevWA, `d_s|ℛ = d_g`, single-circle link, time-shift invariance or structure theory at
`Δ ≥ 2` is used or stated.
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

/-! ## The children -/

variable (E) in
/-- **Child (S-2u-a): own-time far points have regular limits** (Bamler III,
`Lem_weak_bckwds_pseudo`, l.7182–7277; `Thm_limit_from_almost_cone`, l.5742–5770). Data and
hypotheses of (S-2u). For every `C_y` there is `A₀`, independent of `D'` and of the slab limit,
such that the limit `q∞` of row points `qₖ` with `A₀ ≤ m̄ₖ ≤ D'`, `|y(tₖ, qₖ)| ≤ C_y` and
`m̄ₖ → m̄` lies in `ℛ`.

*Why true.* In the static cone `C(⊔ S¹_{θᵢ}) × ℝⁿ⁻²` (`Thm_limit_from_almost_cone`) the singular
set is the axis `{vertex} × ℝⁿ⁻²`. Its points with `|y∞| ≤ C_y + C` have moment
`∫ d(q∞, ·) dν ≤ C_y + C(n)`. So a far limit point is off the axis, hence regular.
*Where the work is.* The step from `A₀ ≤ m̄ₖ` (row distance at the row time `tₖ`) to far-ness of
`q∞` in the limit is a transfer of far-ness from `tₖ` to the past: point convergence within
`Cr` is convergence of backward kernels (journal Definition 6.10). It is the direction of
(KS) and of J630's (R1a-1T); it must not be proved from hKSL, (KS), (KC) or their children.
Candidate non-circular routes: (i) time-wise convergence at `𝔱(q∞)` (the exceptional set of
`IsLimitRowSlabLimit` is `∅`) together with a Bamler II statement that kernel convergence
at a time-wise time is `δ`-convergence in `Z_{𝔱(q∞)}`; (ii) the source's volume argument
(`Cl_x_p_i_existence`, l.7220–7240, `HKPstarVolBound`). *Size:* 200–350, split first.

*Converse.* (S-2u) implies this child (`weakBckwdsDevLimitFarPointRegular_of_momentUpper`). -/
def WeakBckwdsDevLimitFarPointRegularStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ A₀ : ℝ, ∀ D' : ℝ,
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
    qlim ∈ Rl.flow.regularPart

variable (E) in
/-- **Child (S-2u-b): the moment upper bound at a regular limit point** (Bamler III,
`Lem_weak_bckwds_pseudo`, l.7244–7277; `Thm_limit_from_almost_cone`, l.5742–5770). (S-2u) with
the extra hypothesis `q∞ ∈ ℛ`: for every `C_y` there are `C_u, A₀`, independent of `D'` and of
the slab limit, with `m̄ ≤ ρ(o; q∞) + C_u` whenever `q∞ ∈ ℛ`.

*Why true (route of J633's docstring, steps (b), (c)).* (1) Capture: `qₖ → q∞ ∈ ℛ` within
`Cr` gives `d_{tₖ}(qₖ, ψₖ(q∞)) → 0` for the smooth-convergence maps `ψₖ` near `q∞` (Bamler II
Thm 9.31 / 9.58, smooth convergence on `ℛ`; `hB3c` is point compactness only and does not give
this; the times `tₖ - Tₖ → 𝔱(q∞)` vary). (2) Path: by the Gaussian form (F2-a)
read through `ρ` only, `ρ(o; q∞)² = 4τW + Q(q∞)` with `W ∈ [-Y, 0]`, and an `ℛ_{𝔱(q∞)}`-path
from `q∞` of length `≤ Q(q∞)^{1/2} + C` (towards the vertex, then out to cone radius `1/2` and
along `y` to `0`) ends in a compact core `K₁` of the component of `q∞`. Smooth convergence
carries it to rows: `d_{tₖ}(qₖ, K₁ₖ) ≤ Q(q∞)^{1/2} + C + o(1)` (only `d ≤ length`). (3) Centre:
an `H_n`-centre `cₖ` of `ν_{xₖ; tₖ}` has `∫ d(cₖ, ·) dν ≤ (2H_n)^{1/2}`; the Gaussian mass of
`K₁` is bounded below (`IsRowMaximal`), so `d(cₖ, K₁ₖ) ≤ C(n, L)` by Markov. Hence
`m̄ ≤ Q^{1/2} + C ≤ ρ + (8Y)^{1/2} + C`. *Size:* 150–250; split (1) capture (60–100) and
(2)–(3) the path and centre bound (100–150).

*Converse.* (S-2u) implies this child (`weakBckwdsDevLimitRegularMomentUpper_of_momentUpper`). -/
def WeakBckwdsDevLimitRegularMomentUpperStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ Cu A₀ : ℝ, ∀ D' : ℝ,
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
    qlim ∈ Rl.flow.regularPart →
    ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
      mlim ≤ weakBckwdsDevGaussRadius Rl n o qlim + Cu

/-! ## The glue -/

/-- **(S-2u) over (S-2u-a) and (S-2u-b).** Take `A₀ₐ` from (S-2u-a) and `C_u, A₀_b` from
(S-2u-b), and put `A₀ = max A₀ₐ A₀_b`. Then `q∞ ∈ ℛ` by (S-2u-a), and (S-2u-b) gives
`m̄ ≤ ρ(o; q∞) + C_u`. -/
theorem weakBckwdsDevKernelSeparationLimitMomentUpper_of_children
    (hA : WeakBckwdsDevLimitFarPointRegularStatement.{u} E)
    (hB : WeakBckwdsDevLimitRegularMomentUpperStatement.{u} E) :
    WeakBckwdsDevKernelSeparationLimitMomentUpperStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨A₁, hA₁⟩ := hA n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨Cu, A₂, hB₂⟩ := hB n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  refine ⟨Cu, max A₁ A₂, fun D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim hlo hup hy htime
    httend hconv hmt o ho => ?_⟩
  have hreg := hA₁ D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim
    (fun k => (le_max_left A₁ A₂).trans (hlo k)) hup hy htime httend hconv hmt
  exact hB₂ D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim
    (fun k => (le_max_right A₁ A₂).trans (hlo k)) hup hy htime httend hconv hmt hreg o ho

/-! ## The converse: the split adds no strength -/

/-- **(S-2u) implies (S-2u-b)**: (S-2u-b) is (S-2u) with one more hypothesis. -/
theorem weakBckwdsDevLimitRegularMomentUpper_of_momentUpper
    (hU : WeakBckwdsDevKernelSeparationLimitMomentUpperStatement.{u} E) :
    WeakBckwdsDevLimitRegularMomentUpperStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨Cu, A₀, hCu⟩ := hU n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  exact ⟨Cu, A₀, fun D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim hlo hup hy htime httend hconv
    hmt _ o ho => hCu D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim hlo hup hy htime httend hconv
      hmt o ho⟩

/-- **(S-2u) implies (S-2u-a).** Take `C_u, A₀` from (S-2u) and put `A₀' = max A₀ (C_u + 1)`.
If `q∞ ∉ ℛ`, then `ρ(o; q∞) = 0` at the point `o` of the singleton slice at time `0`, so
`m̄ ≤ C_u`, while `m̄ ≥ A₀' ≥ C_u + 1` as a limit of `m̄ₖ ≥ A₀'`. -/
theorem weakBckwdsDevLimitFarPointRegular_of_momentUpper
    (hU : WeakBckwdsDevKernelSeparationLimitMomentUpperStatement.{u} E) :
    WeakBckwdsDevLimitFarPointRegularStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨Cu, A₀, hCu⟩ := hU n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  refine ⟨max A₀ (Cu + 1), fun D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim hlo hup hy htime
    httend hconv hmt => ?_⟩
  by_contra hreg
  obtain ⟨h0, -⟩ := hlim.2.2.2.2.1
  have hne : Nonempty (Rl.flow.Slice ⟨0, h0⟩) :=
    nonempty_of_isProbabilityMeasure (Rl.conjugate.probability ⟨0, h0⟩ : Measure _)
  let o : Rl.flow.SpaceTime := ⟨⟨0, h0⟩, Classical.choice hne⟩
  have h1 := hCu D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim
    (fun k => (le_max_left A₀ (Cu + 1)).trans (hlo k)) hup hy htime httend hconv hmt o rfl
  rw [weakBckwdsDevGaussRadius_eq_zero_of_not_mem Rl n o qlim hreg] at h1
  have h2 : max A₀ (Cu + 1) ≤ mlim := ge_of_tendsto' hmt hlo
  linarith [le_max_right A₀ (Cu + 1)]

/-- **(S-2u) is equivalent to (S-2u-a) and (S-2u-b).** -/
theorem weakBckwdsDevKernelSeparationLimitMomentUpper_iff_children :
    WeakBckwdsDevKernelSeparationLimitMomentUpperStatement.{u} E ↔
      WeakBckwdsDevLimitFarPointRegularStatement.{u} E ∧
        WeakBckwdsDevLimitRegularMomentUpperStatement.{u} E :=
  ⟨fun hU => ⟨weakBckwdsDevLimitFarPointRegular_of_momentUpper hU,
    weakBckwdsDevLimitRegularMomentUpper_of_momentUpper hU⟩,
    fun h => weakBckwdsDevKernelSeparationLimitMomentUpper_of_children h.1 h.2⟩

end RicciFlow.Bamler.Structure
