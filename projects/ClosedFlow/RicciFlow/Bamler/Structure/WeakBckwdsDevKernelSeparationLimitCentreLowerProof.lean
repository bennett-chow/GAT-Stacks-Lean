/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationLimitBoundProof
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel

/-! # (S-2) over a moment upper bound and a radius lower bound (job J633)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 and 7244–7277; `Thm_limit_from_almost_cone`, lines 5742–5770
(`eq_qi_def`, `eq_q_infty_idenitities`).

Target: (S-2) `WeakBckwdsDevKernelSeparationLimitCentreLowerStatement`
(`WeakBckwdsDevKernelSeparationLimitBoundProof.lean`).

**Where the shared radius comes from.** Both halves of the split must use one number `r(q∞)`.
Three sources were checked.
* The offset `r` of the (b-1′) sector chart (`WeakBckwdsDevSlabFarLimitRegularBallStatement'`)
  is not determined by `q∞`. Shrinking the offset shrinks the shifted sector product, so every
  `r' ∈ [Λ, r]` is again a valid offset. In the static `ℝⁿ` limit, with `dev = q∞ + ·` and
  `α = π/2`, every `r ≥ Λ` is valid. So an upper bound `m̄ ≤ r + C` fails for small offsets, and
  a lower bound `∫ d_s(z, ·) dν_{q∞; s} ≥ r - C` fails for large ones. It cannot serve either half.
* The base moment `m̄` itself makes (S-2u) trivial and (S-2l) equal to (S-2). That is no split.
* **Adopted: the Gaussian radius of `q∞`, read off the limit heat kernel.** Let `o` be the
  point of the singleton slice at time `0` and `τ = 𝔱(o) - 𝔱(q∞)`. Put
  `ρ(q∞) = (4τ · (-log((4πτ)^{n/2} K(o; q∞))))^{1/2}`
  (`weakBckwdsDevGaussRadius`). Here `K` is `regularPartHeatKernel`, which is `0` off `ℛ`, so
  `ρ = 0` there (`log 0 = 0`). On `ℛ`, the Gaussian form (F2-a) gives `ρ² = 4τW∞ + q∞ + |y∞|²`,
  which is the squared distance to the apex line plus `4τW∞`, with `W∞ ∈ [-Y, 0]`. So `ρ` is the
  apex distance up to `(8Y)^{1/2}`, and it is within `C_y` of the cone radius when `|y∞| ≤ C_y`.
  `ρ` is a definition, not an existential. Both children read it at the same `o` and `q∞`, so
  nothing is obtained twice. The definition uses no open child: (F2-a) only explains the value.

**Split.**
* (S-2u) `WeakBckwdsDevKernelSeparationLimitMomentUpperStatement`: `m̄ ≤ ρ(q∞) + C_u`. This
  uses the rows and `ℛ`-paths, with `d ≤ length` only.
* (S-2l) `WeakBckwdsDevKernelSeparationLimitRadiusLowerStatement`:
  `∫ d_s(z, ·) dν_{q∞; s} ≥ ρ(q∞) - C_l` when `∫ d_s(z, ·) dν_s ≤ C₃`. This is limit only.
* Glue (proved): `weakBckwdsDevKernelSeparationLimitCentreLower_of_children`, with
  `C₂ = C_u + C_l`.

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1)/(K1-a), CurvBall lemmas, `hstar`, `NashRowOriginalRadius*`, `hDevWA`,
hLim-Gen, CSR, Prop 17.1, Thm 2.5 or any spine box. No statement uses `d_s|ℛ = d_g`, a
single-circle link, time-shift invariance or `hessTensorAt`.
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

/-! ## The shared radius -/

/-- **The Gaussian radius of `q` seen from `o`.** With `τ = 𝔱(o) - 𝔱(q)` and `K` the heat
kernel on the regular part, this is `(4τ · (-log((4πτ)^{n/2} K(o; q))))^{1/2}`. It is `0` where
`K(o; q) = 0`, in particular off `ℛ`. For a Gaussian
`K(o; q) = (4πτ)^{-n/2} e^{-W - Q/(4τ)}` its square is `4τW + Q`. In the cone limit of
`Thm_limit_from_almost_cone` (`eq_qi_def` at `i = ∞`), `Q = q∞ + |y∞|²` is the squared
distance to the apex line. -/
def weakBckwdsDevGaussRadius {I : Set ℝ} (R : MetricFlowPair.{u} I) (n : ℕ)
    (o q : R.flow.SpaceTime) : ℝ :=
  Real.sqrt (4 * ((o.time : ℝ) - q.time) *
    -Real.log ((4 * Real.pi * ((o.time : ℝ) - q.time)) ^ ((n : ℝ) / 2) *
      R.flow.regularPartHeatKernel o q))

/-! ## The children -/

variable (E) in
/-- **Child (S-2u): the moment upper bound by the Gaussian radius** (Bamler III,
`Lem_weak_bckwds_pseudo`, lines 7186–7199 and 7262–7277; `Thm_limit_from_almost_cone`,
lines 5742–5770). Data and hypotheses of (S-2). For every `C_y` there are `C_u, A₀`,
independent of `D'` and of the limit. For every point `o` of the slice at time `0`,
`m̄ ≤ ρ(q∞) + C_u`, where `ρ = weakBckwdsDevGaussRadius`.

*Why true.* (a) Far points are regular. For `A₀` large the limit `q∞` lies in `ℛ`, on a
component `C(S¹_{θ₁}) × ℝⁿ⁻²` with cone radius `r(q∞) ≥ A₀ - C_y - C(n, L)`. This is the
(b-1′) content with `s₀ₖ = tₖ`, and its source is `Lem_weak_bckwds_pseudo` l.7262–7277. Here
`ρ(q∞) = (r² + |y∞|² + 4τW∞)^{1/2} ≥ r(q∞) - (8Y)^{1/2}`. (b) Paths through `ℛ`. Take the
radial segment from `q∞` down to cone radius `1`, then the `y`-segment to `y = 0`, all inside
`ℛ_{t∞}`. Its length is at most `r(q∞) + C_y`. It ends in a compact core `K₁` of the component.
Smooth convergence on `ℛ` (Bamler II Thm 9.31) carries it to row paths, so
`d_{tₖ}(qₖ, K₁ₖ) ≤ r(q∞) + C_y + o(1)`; this uses only `d ≤ length`. (c) An `H_n`-centre
`cₖ` of `ν_{xₖ; tₖ}` has `∫ d(cₖ, ·) dν ≤ 2 H_n^{1/2}`. The Gaussian mass of `K₁` is at least
the link share `ℓ_min(L.Link)/ℓ(L.Link)` times a constant, uniform in the limit by
`IsRowMaximal`. By Markov, `d(cₖ, K₁ₖ) ≤ C(n, L)`. So `mₖ ≤ r(q∞) + C_y + C(n, L)`. Take
`C_u = C_y + (8Y)^{1/2} + C(n, L)`. If `q∞ ∉ ℛ`, then `ρ = 0`, and (a) with `A₀ > C_u` rules
this case out. *Size:* 250–350; split (S-2u-a) far points are regular with a Gaussian chart
(capture plus (F2-a) at `q∞`, 150–200) and (S-2u-b) the path bound (100–150).

*Refute note.* Static `ℝⁿ`: `K(o; q) = (4πτ)^{-n/2} e^{-|q|²/(4τ)}`, so `ρ(q) = |q|` and
`m̄ ≤ |q| + (4n)^{1/2}`. Static cone `C(S¹_θ) × ℝⁿ⁻²`: `ρ² = r² + |y|² + 4τW`, and
`m̄ ≤ r + C_y + C(n, θ)`. -/
def WeakBckwdsDevKernelSeparationLimitMomentUpperStatement : Prop :=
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
    ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
      mlim ≤ weakBckwdsDevGaussRadius Rl n o qlim + Cu

variable (E) in
/-- **Child (S-2l): the radius lower bound, limit only** (Bamler III,
`Lem_weak_bckwds_pseudo`, lines 7262–7277; `Thm_limit_from_almost_cone`, lines 5742–5770).
Data of (S-2). For every `C₃` there is `C_l`, independent of the slab limit (hence of `D'`).
Along every slab limit `(κ₀, Rl, Cr)`, take any point `q∞` with `𝔱(q∞) ∈ [-2, -1]`, the point
`o` of the slice at time `0`, a time `s ∈ [-132, 𝔱(q∞)]` and `z ∈ 𝒳_s` with
`∫ d_s(z, ·) dν_s ≤ C₃`. Then `ρ(q∞) - C_l ≤ ∫ d_s(z, ·) dν_{q∞; s}`.

*Why true.* If `q∞ ∉ ℛ`, then `ρ = 0` and the claim holds for `C_l ≥ 0`. If `q∞ ∈ ℛ`, then
`ρ(q∞)` is at most the distance `a(q∞)` to the apex line of the cone
`C(N) × ℝⁿ⁻²` (`W∞ ≤ 0`). On this static cone `a` is the radial function of the cone
`C(N * S^{n-3})`, so `Δa = (n - 1)/a ≥ 0`. The axis has codimension `2`, so `a` is
subharmonic across it. Hence `∫ a dν_{q∞; s} ≥ a(q∞)`, while `∫ a dν_s ≤ C(n)` for `|s| ≤ 132`.
Then `a(z) ≤ C₃ + C(n)`, and `∫ d_s(z, ·) dν_{q∞; s} ≥ ∫ a dν_{q∞; s} - a(z)`. This needs `a`
to be `1`-Lipschitz for `d_s`, that is, a LOWER bound on `d_s`. That is the crux. It must
not use `d_s|ℛ = d_g`, the structure theory at `Δ ≥ 3`, or a single-circle link. Candidate
routes are as follows. (i) Prove the lower bound on the rows and pass it through `Cr`; `W₁`
continuity at good times holds by (KS-L1)(4). (ii) Use only the `W₁` pivot and `1`-Lipschitz
functions built from heat flows, which are `1`-Lipschitz by `W₁` monotonicity. The local
isometry on regular balls (Thm 15.80) alone does not suffice, since `𝒳_s` is not known to be
a length space. *Size:* 250–400 (split first).

*Refute note.* Static `ℝⁿ`: `ρ(q) = |q|`, `|z| ≤ C₃` by Jensen, and
`∫ |z - w| dν_{q; s} ≥ |q| - C₃`, so `C_l = C₃`. Static cone with the vertex Gaussian:
`C_l = C₃ + C(n)`. -/
def WeakBckwdsDevKernelSeparationLimitRadiusLowerStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C₃ : ℝ, ∃ Cl : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ qlim : Rl.flow.SpaceTime, (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
  ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
  ∀ (s : Rl.times) (hs : s ≤ qlim.time), -132 ≤ (s : ℝ) →
  ∀ z : Rl.flow.Slice s,
    ∫ w, dist z w ∂(Rl.conjugate.probability s : Measure (Rl.flow.Slice s)) ≤ C₃ →
    weakBckwdsDevGaussRadius Rl n o qlim - Cl ≤
      ∫ w, dist z w ∂(Rl.flow.kernel s qlim.time hs qlim.point)

/-! ## The glue -/

/-- **(S-2) over (S-2u) and (S-2l).** Take `C_u, A₀` from (S-2u) at `C_y` and `C_l` from
(S-2l) at `C₃`, and put `C₂ = C_u + C_l`. Both children are read at the same point `o` of the
singleton slice at time `0` and the same `q∞`. So
`m̄ - C₂ ≤ ρ(q∞) - C_l ≤ ∫ d_s(z, ·) dν_{q∞; s}`. -/
theorem weakBckwdsDevKernelSeparationLimitCentreLower_of_children
    (hU : WeakBckwdsDevKernelSeparationLimitMomentUpperStatement.{u} E)
    (hLo : WeakBckwdsDevKernelSeparationLimitRadiusLowerStatement.{u} E) :
    WeakBckwdsDevKernelSeparationLimitCentreLowerStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy C₃
  obtain ⟨Cu, A₀, hCu⟩ := hU n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨Cl, hCl⟩ := hLo n hdim h2n Y X D ε y U ψ hrows t ht L hL C₃
  refine ⟨Cu + Cl, A₀, fun D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim hlo hup hy htime
    httend hconv hmt s hs h132 z hz => ?_⟩
  obtain ⟨h0, -⟩ := hlim.2.2.2.2.1
  have hne : Nonempty (Rl.flow.Slice ⟨0, h0⟩) :=
    nonempty_of_isProbabilityMeasure (Rl.conjugate.probability ⟨0, h0⟩ : Measure _)
  let o : Rl.flow.SpaceTime := ⟨⟨0, h0⟩, Classical.choice hne⟩
  have ho : (o.time : ℝ) = 0 := rfl
  have h1 := hCu D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim hlo hup hy htime httend hconv hmt
    o ho
  have h2 := hCl ξ hξ hD κ₀ Rl Cr hlim qlim htime o ho s hs h132 z hz
  linarith

/-- **(KS-L2) over (S-2u) and (S-2l)**, through J618's closer
`weakBckwdsDevKernelSeparationLimitBound_of_centreLower`. -/
theorem weakBckwdsDevKernelSeparationLimitBound_of_momentUpper_radiusLower
    (hU : WeakBckwdsDevKernelSeparationLimitMomentUpperStatement.{u} E)
    (hLo : WeakBckwdsDevKernelSeparationLimitRadiusLowerStatement.{u} E) :
    WeakBckwdsDevKernelSeparationLimitBoundStatement.{u} E :=
  weakBckwdsDevKernelSeparationLimitBound_of_centreLower
    (weakBckwdsDevKernelSeparationLimitCentreLower_of_children hU hLo)

end RicciFlow.Bamler.Structure
