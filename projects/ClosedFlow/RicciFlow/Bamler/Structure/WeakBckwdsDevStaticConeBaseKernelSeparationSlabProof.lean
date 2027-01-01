/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeBaseKernelSeparationProof
import RicciFlow.Bamler.Structure.CentredPastFlatLimitAdapterChildren

/-! # (KS-L) over a passage child and a limit-bound child (job J604)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 and 7244–7277.

Target: (KS-L) `WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement`
(`WeakBckwdsDevStaticConeBaseKernelSeparationProof.lean`).

**Argument.** Fix `C_y` and take `B, A₀` from the limit bound (KS-L2). Suppose (KS-L) fails
along a slab limit `(κ₀, Rl, Cr)`. Then the separation fails at frequently many rows, so along
a subsequence `φ` every row has a bad pair `(s₀ₖ, qₖ)`
(`WeakBckwdsDevKernelSeparationBadAt`). The passage child (KS-L1) captures the `qₖ` at the
slices `tₖ` within `Cr`, extracts the limit `m̄` of the base moments `∫ d_{tₖ}(qₖ, ·) dν_x`, and
transfers the failure to a limit time `s ∈ [-132, t∞]`: no `1`-Lipschitz `h` on `𝒳_s` has
`∫ h dν_{q∞; s} - ∫ h dν_{x∞; s} > m̄ - B`. The limit bound (KS-L2) produces such an `h`.

**Split.**
* (KS-L1) `WeakBckwdsDevKernelSeparationSlabPassageStatement`: capture plus `W₁` passage.
* (KS-L2) `WeakBckwdsDevKernelSeparationLimitBoundStatement`: the `ℛ`-level limit bound.
* Glue (proved): `weakBckwdsDevStaticConeBaseKernelSeparationSlab_of_children`.

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1)/(K1-a), CurvBall lemmas, `hstar`, `NashRowOriginalRadius*`, `hDevWA`,
hLim-Gen, CSR, Prop 17.1, Thm 2.5 or any spine box. No statement uses `d_s|ℛ = d_g`.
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

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Vocabulary -/

/-- The base moment `∫ d_t(q, ·) dν_{x, T; t}` of a row point `q` at the slice `t`. -/
def weakBckwdsDevBaseMoment (X : ClosedUnitRicciSource.{u} E) (t : ℝ) (q : X.data.M) : ℝ :=
  ∫ w, weakBckwdsDevDist X t q w
    ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t)

/-- **A bad pair for (KS) at one row**: `s₀ ∈ [T - 131, t]` and `q` satisfy the hypotheses of
`WeakBckwdsDevKernelSeparationAt` (moment in `[A₀, D']`, `|yⱼ(t, q)| ≤ C_y`), and every
`1`-Lipschitz `h` for `d_{s₀}` has `∫ h dν_{q, t; s₀} - ∫ h dν_{x, T; s₀} < ∫ d_t(q, ·) dν - B`. -/
def WeakBckwdsDevKernelSeparationBadAt (X : ClosedUnitRicciSource.{u} E) {m : ℕ}
    (y : Fin m → ℝ → X.data.M → ℝ) (t Cy B A₀ D' s₀ : ℝ) (q : X.data.M) : Prop :=
  s₀ ∈ Icc (X.time - 131) t ∧ A₀ ≤ weakBckwdsDevBaseMoment X t q ∧
    weakBckwdsDevBaseMoment X t q ≤ D' ∧ (∀ j, |y j t q| ≤ Cy) ∧
    ∀ h : X.data.M → ℝ, (∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s₀ a b) →
      (∫ w, h w ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel t q s₀)) -
          ∫ w, h w ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
            X.data.basepoint s₀) < weakBckwdsDevBaseMoment X t q - B

/-- **Failure of (KS) at one row gives a bad pair.** -/
theorem exists_weakBckwdsDevKernelSeparationBadAt_of_not {X : ClosedUnitRicciSource.{u} E}
    {m : ℕ} {y : Fin m → ℝ → X.data.M → ℝ} {t Cy B A₀ D' : ℝ}
    (hne : ¬ WeakBckwdsDevKernelSeparationAt X y t Cy B A₀ D') :
    ∃ s₀ q, WeakBckwdsDevKernelSeparationBadAt X y t Cy B A₀ D' s₀ q := by
  by_contra hno
  apply hne
  intro s₀ hs₀ q hlo hup hy
  by_contra hh
  push Not at hh
  exact hno ⟨s₀, q, hs₀, hlo, hup, hy, hh⟩

/-- **(KS) in a limit at one point and one earlier time.** There is a `1`-Lipschitz `h` on the
slice `𝒳_s`, integrable for `ν_{q; s}` and for the distinguished measure `ν_s` of the pair,
with `c < ∫ h dν_{q; s} - ∫ h dν_s`. -/
def WeakBckwdsDevLimitKernelSeparates {I : Set ℝ} (R : MetricFlowPair.{u} I)
    (q : R.flow.SpaceTime) (s : R.times) (hs : s ≤ q.time) (c : ℝ) : Prop :=
  ∃ h : R.flow.Slice s → ℝ, LipschitzWith 1 h ∧
    Integrable h (R.flow.kernel s q.time hs q.point) ∧
    Integrable h (R.conjugate.probability s : Measure (R.flow.Slice s)) ∧
    c < (∫ w, h w ∂(R.flow.kernel s q.time hs q.point)) -
      ∫ w, h w ∂(R.conjugate.probability s : Measure (R.flow.Slice s))

/-! ## The children -/

variable (E) in
/-- **Child (KS-L1): capture and `W₁` passage of bad pairs** (Bamler III, `Lem_weak_bckwds_pseudo`,
lines 7244–7277; Bamler II point compactness). Data of (KS-L), any constants `C_y, B, A₀, D'`, a
slab limit `(κ₀, Rl, Cr)` and a subsequence `φ` along which every row
`X (L.subsequence (ξ (κ₀ (φ k))))` has a bad pair `(s₀ₖ, qₖ)`. Then along a further subsequence
`κ`: the `qₖ` at the shifted slices `tₖ - Tₖ` converge within `Cr` to `q∞` with
`t∞ ∈ [-2, -1]`, the base moments converge to some `m̄`, and at some limit time
`s ∈ [-132, t∞]` the limit separation with constant `m̄ - B` fails.

*Why true.* (1) Capture: (B3-c) `WeakBckwdsDevSlabFarPointCaptureStatement` with `s₀ := t`
(moment `≤ D'`) after reindexing the slab limit to the bad subsequence
(`isLimitRowSlabLimit_subseq`); `tₖ - Tₖ ∈ [-2, -1]`. (2) The moments lie in `[A₀, D']`: a
convergent subsequence. (3) Pass to `s₀ₖ - Tₖ → s∞ ∈ [-131, t∞]` and put `s = s∞ - 1/2`.
Failure at `s₀ₖ` gives failure at the earlier time `Tₖ + s` (the heat flow from `Tₖ + s` to
`s₀ₖ` of a `1`-Lipschitz function is `1`-Lipschitz, the dual of `W₁` monotonicity; the
kernels reproduce), the rows living on `[Tₖ - Dₖ, Tₖ]`, `Dₖ → ∞`. (4) At the fixed time `s`,
convergence within `Cr` (uniform on compact intervals, bad set `∅`) gives `W₁` convergence of the
embedded kernels `ν_{qₖ; s}` and `ν_{xₖ; s}` in the correspondence space; a `1`-Lipschitz `h` on
`𝒳_s` extends (McShane) to the correspondence space and pulls back to `1`-Lipschitz row
functions, so the row failure passes to `≤ m̄ - B`. No Bamler III content; no `d_s|ℛ = d_g`.
*Size:* 200–300; split (1)+(2) / (3) / (4).

*Refute note.* Flat tori of growing size: bad pairs do not exist for `B > √(4n)`, so the
statement is vacuous there; for smaller `B` the identity correspondence gives the passage. -/
def WeakBckwdsDevKernelSeparationSlabPassageStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy B A₀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ (s₀ : ℕ → ℝ) (q : ∀ k, (X (L.subsequence (ξ (κ₀ (φ k))))).data.M),
    (∀ k, WeakBckwdsDevKernelSeparationBadAt (X (L.subsequence (ξ (κ₀ (φ k)))))
      (y (L.subsequence (ξ (κ₀ (φ k))))) (t (L.subsequence (ξ (κ₀ (φ k))))) Cy B A₀ D'
      (s₀ k) (q k)) →
  ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ (qlim : Rl.flow.SpaceTime) (mlim : ℝ),
    (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) ∧
    Tendsto (fun k => t (L.subsequence (ξ (κ₀ (φ (κ k))))) -
      (X (L.subsequence (ξ (κ₀ (φ (κ k)))))).time) atTop (𝓝 (qlim.time : ℝ)) ∧
    CentredLimitPointsConverge Cr (φ ∘ κ)
      (fun k => t (L.subsequence (ξ (κ₀ (φ (κ k))))) -
        (X (L.subsequence (ξ (κ₀ (φ (κ k)))))).time)
      (fun k => q (κ k)) qlim ∧
    Tendsto (fun k => weakBckwdsDevBaseMoment (X (L.subsequence (ξ (κ₀ (φ (κ k))))))
      (t (L.subsequence (ξ (κ₀ (φ (κ k)))))) (q (κ k))) atTop (𝓝 mlim) ∧
    ∃ (s : Rl.times) (hs : s ≤ qlim.time), -132 ≤ (s : ℝ) ∧
      ¬ WeakBckwdsDevLimitKernelSeparates Rl qlim s hs (mlim - B)

variable (E) in
/-- **Child (KS-L2): the `ℛ`-level limit bound** (Bamler III, `Lem_weak_bckwds_pseudo`,
lines 7186–7199 and 7262–7277; `Thm_limit_from_almost_cone`, lines 5742–5770). Data of (KS-L).
For every `C_y` there are `B, A₀`, independent of `D'` and of the limit, such that: along every
slab limit `(κ₀, Rl, Cr)` and subsequence `κ`, if row points `qₖ` with base moments in `[A₀, D']`
and `|y(qₖ)| ≤ C_y` converge within `Cr` at the shifted slices `tₖ - Tₖ` to `q∞`
(`t∞ ∈ [-2, -1]`) and their moments converge to `m̄`, then at every limit time
`s ∈ [-132, t∞]` some `1`-Lipschitz `h` on `𝒳_s` has `∫ h dν_{q∞; s} - ∫ h dν_{x∞; s} > m̄ - B`.

*Why true.* (b-1′) puts `q∞` in a developed flat sector of `ℛ` with cone radius `r(q∞) ≥ Λ`,
the sector component being `C(S¹_{θ₁}) × ℝⁿ⁻²`. Upper bound on `m̄`: an `H_n`-centre `zₖ` of
`ν_{xₖ; tₖ}` gives `mₖ ≤ d_{tₖ}(qₖ, zₖ) + √(2 H_n)`, and `d_{tₖ}` is bounded by lengths of
paths through the smoothly converging region of `ℛ`, so `m̄ ≤ r(q∞) + C_y + C(n, L)`. Lower
bound on the separation: the crux, a `1`-Lipschitz (for `d_s`) function `h` on `𝒳_s` that
agrees with the cone radius up to `C(n, L)` where `ν_{q∞; s}` and `ν_{x∞; s}` live; candidate
`h = d_s(·, A)` for a closed `A` (automatically `1`-Lipschitz), upper bounds from `d_s ≤` length
metric, lower bounds only from `1`-Lipschitz functions and the `W₁` pivot; `ν_{x∞; s}(𝒮_s) = 0`
(every `s < 0`), the Gaussian cone measure per link component and pole drift give
`∫ h dν_{q∞; s} ≥ r(q∞) - C` and `∫ h dν_{x∞; s} ≤ C`. Take `B = C_y + 2 C(n, L) + 1`.
No `d_s|ℛ = d_g`. *Size:* 250–400; split upper moment bound / separating `h`.

*Refute note.* Flat tori of growing size: `Rl` is the static `ℝⁿ` with `ν_{x∞; s}` the Gaussian
at `0`; a linear `h` in the direction of `q∞` gives exactly `|q∞|`, and `m̄ ≤ |q∞| + √(4n)`.
The cone model `C(S¹_θ) × ℝⁿ⁻²` with `h = r` (subharmonic) gives the same with `C_y`. -/
def WeakBckwdsDevKernelSeparationLimitBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ B A₀ : ℝ, ∀ D' : ℝ,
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
      WeakBckwdsDevLimitKernelSeparates Rl qlim s hs (mlim - B)

/-! ## The glue -/

/-- **(KS-L) over (KS-L1) and (KS-L2).** Take `B, A₀` from (KS-L2). If (KS-L) failed along a
slab limit, a subsequence of bad rows (`Filter.extraction_of_frequently_atTop`) with chosen bad
pairs would, by (KS-L1), produce a limit configuration where the limit separation with constant
`m̄ - B` fails, contradicting (KS-L2) along the composed subsequence. -/
theorem weakBckwdsDevStaticConeBaseKernelSeparationSlab_of_children
    (hP : WeakBckwdsDevKernelSeparationSlabPassageStatement.{u} E)
    (hLB : WeakBckwdsDevKernelSeparationLimitBoundStatement.{u} E) :
    WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨B, A₀, hBA⟩ := hLB n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  refine ⟨B, A₀, fun D' ξ hξ hD κ₀ Rl Cr hlim => ?_⟩
  by_contra hne
  obtain ⟨φ, hφ, hbad⟩ := Filter.extraction_of_frequently_atTop (Filter.not_eventually.1 hne)
  choose s₀ q hq using fun k => exists_weakBckwdsDevKernelSeparationBadAt_of_not (hbad k)
  obtain ⟨κ, hκ, qlim, mlim, htime, httend, hconv, hmt, s, hs, hs132, hnot⟩ :=
    hP n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy B A₀ D' ξ hξ hD κ₀ Rl Cr hlim φ hφ s₀ q hq
  exact hnot (hBA D' ξ hξ hD κ₀ Rl Cr hlim (φ ∘ κ) (hφ.comp hκ) (fun k => q (κ k)) qlim mlim
    (fun k => (hq (κ k)).2.1) (fun k => (hq (κ k)).2.2.1) (fun k => (hq (κ k)).2.2.2.1)
    htime httend hconv hmt s hs hs132)

end RicciFlow.Bamler.Structure
