/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationCollarSplit

/-! # (KC-c) the far moment of the Gaussian radius: split (job J731)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
l.7262–7277; `Thm_limit_from_almost_cone`, l.5742–5770 (`eq_qi_def`, `eq_q_infty_idenitities`).
Target: (KC-c) `WeakBckwdsDevLimitGaussRadiusFarMomentStatement`
(`WeakBckwdsDevKernelSeparationCollarSplit.lean`, J667).

**Over-strength check of (KC-c).** `m̄ - B_m ≤ ∫ ρ(o; s, ·) dν_{q∞; s}` for `s ∈ [-132, 𝔱(q∞)]`,
with `B_m, A₀` independent of `D'` and of the slab limit. Since `A₀ ≤ m̄` may be large, the
statement forces `ρ(o; s, ·)` to be `ν_{q∞; s}`-integrable (otherwise the integral is `0`). In
the static models this holds: `ρ ≤ d(·, apex)` and `ν_{q∞; s}` is Gaussian. Static `ℝⁿ`:
`∫ |w| dν_{q; s} ≥ |q|` (Jensen) and `m̄ ≤ |q| + (4n)^{1/2}`. Static cone
`C(⊔ S¹_{θᵢ}) × ℝⁿ⁻²` with `K(o; ·) = (4πτ)^{-n/2} e^{-W - Q/(4τ)}`, `W ∈ [-Y, 0]`:
`ρ(q) ≤ Q(q)^{1/2} ≤ ∫ Q^{1/2} dν_{q; s} ≤ ∫ ρ dν_{q; s} + (528 Y)^{1/2}`. Not over-strong.

**Split.** Both halves read the same `ρ(o; q∞)` (J633's `weakBckwdsDevGaussRadius`, a
definition), at the same `o` and `q∞`; nothing is obtained twice and no (F2-a) witness is shared.
* (S-2u) `WeakBckwdsDevKernelSeparationLimitMomentUpperStatement` (J633, existing, open):
  `m̄ ≤ ρ(q∞) + C_u`. Rows, paths in `ℛ`, `d ≤ length` only.
* (KC-c-mv) `WeakBckwdsDevLimitGaussRadiusMeanValueStatement` (new, limit only, `q∞ ∈ ℛ`):
  `ρ(o; q∞) - C_m ≤ ∫ ρ(o; s, ·) dν_{q∞; s}`. No `A₀`, no `D'`, no row point.

**Proved here.**
* `weakBckwdsDevGaussRadius_nonneg`, `weakBckwdsDevGaussRadius_eq_zero_of_not_mem`
  (`ρ = 0` off `ℛ`, since `K = 0` there and `log 0 = 0`).
* `weakBckwdsDevLimitGaussRadiusFarMoment_of_children`: (KC-c) ⇐ (S-2u) + (KC-c-mv), with
  `B_m = C_u + max C_m 0` and `A₀` from (S-2u). The case `q∞ ∉ ℛ` is closed here
  (`ρ(q∞) = 0 ≤ ∫ ρ`).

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

/-! ## The Gaussian radius off the regular part -/

/-- The Gaussian radius is nonnegative (it is a square root). -/
theorem weakBckwdsDevGaussRadius_nonneg {I : Set ℝ} (R : MetricFlowPair.{u} I) (n : ℕ)
    (o q : R.flow.SpaceTime) : 0 ≤ weakBckwdsDevGaussRadius R n o q :=
  Real.sqrt_nonneg _

/-- **`ρ = 0` off `ℛ`.** There `K(o; q) = 0` and `log 0 = 0`. -/
theorem weakBckwdsDevGaussRadius_eq_zero_of_not_mem {I : Set ℝ} (R : MetricFlowPair.{u} I)
    (n : ℕ) (o q : R.flow.SpaceTime) (hq : q ∉ R.flow.regularPart) :
    weakBckwdsDevGaussRadius R n o q = 0 := by
  unfold weakBckwdsDevGaussRadius
  rw [regularPartHeatKernel_of_not_mem (F := R.flow) (x := o) (y := q) (fun h => hq h.1)]
  simp

/-! ## The child -/

variable (E) in
/-- **Child (KC-c-mv): the mean-value inequality for the Gaussian radius** (Bamler III,
`Lem_weak_bckwds_pseudo`, l.7262–7277; `Thm_limit_from_almost_cone`, l.5742–5770). Row data
of (KC) only. There is `C_m`, independent of the slab limit, such that along every slab limit,
for every regular `q∞` with `𝔱(q∞) ∈ [-2, -1]`, the point `o` of the slice at time `0` and every
`s ∈ [-132, 𝔱(q∞)]`, `ρ(o; q∞) - C_m ≤ ∫ ρ(o; s, ·) dν_{q∞; s}`.

*Why true (route).* By (F2-a) `WeakBckwdsDevSlabPoleKernelGaussianStatement`,
`K(o; ·) = (4πτ)^{-n/2} e^{-W - Q/(4τ)}` on `ℛ` with `Q = q + |y|²` static. Only `W` and `Q` may
be used (the split `Q = q + |y|²` is NOT unique, J721 trap); `W` is unique (the second clause
makes `Q` constant along worldlines), hence so is `Q = 4τ(f - W)`. Then:
(1) `W ∈ [-Y, 0]` (`W` is the Nash entropy of `o`, as `∫ Q dν_s = 2nτ`); so on `ℛ_s`,
`Q^{1/2} - (528 Y)^{1/2} ≤ ρ(o; s, ·) ≤ Q^{1/2}` (`τ ≤ 132`), and `ρ(o; q∞) ≤ Q(q∞)^{1/2}`.
(2) `ΔQ = 2n` and `|∇Q|² = 4Q` on `ℛ` (`eq_q_infty_idenitities`), so
`Δ Q^{1/2} = (n - 1) Q^{-1/2} ≥ 0`: `Q^{1/2}` is a static subsolution, continuous and bounded
near `𝒮`, which has zero capacity (codimension `2`), and `ν_{q∞; s}(𝒮_s) = 0`.
(3) Hence `∫ Q^{1/2} dν_{q∞; s} ≥ Q(q∞)^{1/2}` (Gaussian tails make `Q^{1/2}` integrable), and
`C_m = (528 Y)^{1/2}`. Upper bounds on `ρ` and a mean-value inequality only; no lower bound on
`d_s`, no Gaussian lower bound in terms of `d_s`. *Size:* 200–300; split (1) sandwich plus
integrability (80–120, from (F2-a) at a canonical `W`) and (2)–(3) the subsolution mean value
on the limit (150–200).

*Model check.* Static `ℝⁿ`: `ρ = |·|`, `∫ |w| dν_{q; s} ≥ |q|`, `C_m = 0`. Static cone with
the vertex Gaussian: `C_m = (528 Y)^{1/2}`. -/
def WeakBckwdsDevLimitGaussRadiusMeanValueStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ Cm : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ qlim : Rl.flow.SpaceTime, qlim ∈ Rl.flow.regularPart →
    (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
  ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
  ∀ (s : Rl.times) (hs : s ≤ qlim.time), -132 ≤ (s : ℝ) →
    weakBckwdsDevGaussRadius Rl n o qlim - Cm ≤
      ∫ w, weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩ ∂(Rl.flow.kernel s qlim.time hs qlim.point)

/-! ## The glue -/

/-- **(KC-c) over (S-2u) and (KC-c-mv).** Take `C_u, A₀` from (S-2u) and `C_m` from (KC-c-mv);
put `B_m = C_u + max C_m 0`. Then `m̄ ≤ ρ(q∞) + C_u`, and `ρ(q∞) - max C_m 0 ≤ ∫ ρ dν_{q∞; s}`:
by (KC-c-mv) if `q∞ ∈ ℛ`, and because `ρ(q∞) = 0 ≤ ∫ ρ` otherwise. -/
theorem weakBckwdsDevLimitGaussRadiusFarMoment_of_children
    (hU : WeakBckwdsDevKernelSeparationLimitMomentUpperStatement.{u} E)
    (hM : WeakBckwdsDevLimitGaussRadiusMeanValueStatement.{u} E) :
    WeakBckwdsDevLimitGaussRadiusFarMomentStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨Cu, A₀, hCu⟩ := hU n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨Cm, hCm⟩ := hM n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨Cu + max Cm 0, A₀, fun D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim h1 h2 h3 h4 h5 h6 h7
    o ho s hs h132 => ?_⟩
  have hup := hCu D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim h1 h2 h3 h4 h5 h6 h7 o ho
  have hint : 0 ≤ ∫ w, weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩
      ∂(Rl.flow.kernel s qlim.time hs qlim.point) :=
    integral_nonneg fun w => weakBckwdsDevGaussRadius_nonneg Rl n o ⟨s, w⟩
  by_cases hreg : qlim ∈ Rl.flow.regularPart
  · have hmv := hCm ξ hξ hD κ₀ Rl Cr hlim qlim hreg h4 o ho s hs h132
    linarith [le_max_left Cm 0]
  · have h0 := weakBckwdsDevGaussRadius_eq_zero_of_not_mem Rl n o qlim hreg
    linarith [le_max_right Cm 0]

end RicciFlow.Bamler.Structure
