/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationRouteRedesign
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationLimitCentreLowerProof

/-! # (KC) the collar certificate: split over a concrete core set (job J667)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199 (split cone limit), l.7239–7277 (`Cl_x_pp_no_expansion`, `eq_bounds_limit_mu`).

Target: (KC) `WeakBckwdsDevKernelSeparationLimitCollarStatement`
(`WeakBckwdsDevKernelSeparationRouteRedesign.lean`, J654).

**The shared object is a definition, not an existential.** The children of (KC) must use one
set `V` and one function `ϱ`. The cone radius of the regular component of `q∞` has no
definition on the limit (it is read through charts that are themselves existential), so it
cannot be shared by parallel children. Instead, the shared object is the **core**
`𝒦_s(r₁) = {w ∈ 𝒳_s | ρ(o; s, w) ≤ r₁}` (`weakBckwdsDevLimitCore`), where `ρ` is J633's
Gaussian radius `weakBckwdsDevGaussRadius` read at the singleton point `o` at time `0`. Since
`ρ = 0` where `K(o; ·) = 0`, the core contains every singular point (in particular the cone
axis) and every regular component where the kernel is large. Then

* `ϱ = d_s(·, 𝒦)` and `V = {ϱ > 0}`. Since `Vᶜ = closure 𝒦`, `d_s(·, Vᶜ) = d_s(·, 𝒦)`
  (`weakBckwdsDev_infDist_compl_setOf_pos`). So the collar inequality `ϱ ≤ d_s(·, Vᶜ)` of the
  certificate is an equality, and `V.indicator ϱ = ϱ`. The geometric collar content (lower bounds
  on `d_s` from rows being length spaces) moves into child (KC-a) below, as an integrated lower
  bound against the Gaussian radius.
* Integrability of `d_s(·, 𝒦)` for `ν_{q∞; s}` and `ν_s` follows from (S-1) (proved, J618).

**Children** (all over the data of (KC); the core and `ρ` are definitions, so nothing is
obtained twice; `o` is constructed once in the glue and passed to (KC-a) and (KC-c)):
* (KC-a) `WeakBckwdsDevLimitCoreCollarStatement`: `∫ ρ dν_{q∞; s} - B_a ≤ ∫ d_s(·, 𝒦) dν_{q∞; s}`.
  The collar bound: far from the core, `d_s(w, 𝒦) ≥ r(w) - r₂` (row curves leaving the far flat
  region cross a compact collar of `ℛ`); and `ρ ≤ r + |y|`. 250–350.
* (KC-b) `WeakBckwdsDevLimitCoreBaseMomentStatement`: `∫ d_s(·, 𝒦) dν_s ≤ B₂`. Upper bounds on
  `d_s` only (radial segments in `ℛ` towards the apex, `d ≤ length`), and the Gaussian form of
  `ν_s` on `ℛ`. 100–150.
* (KC-c) `WeakBckwdsDevLimitGaussRadiusFarMomentStatement`: `m̄ - B_m ≤ ∫ ρ dν_{q∞; s}`.
  `m̄ ≤ ρ(q∞) + C_u` (the upper-bound direction of (S-2u), J633, paths in `ℛ`) and the mean-value
  inequality for the subharmonic apex distance `√Q`, `ρ ≥ √Q - (528 Y)^{1/2}`. 200–300.

**Proved here.**
* `weakBckwdsDev_infDist_compl_setOf_pos`, `weakBckwdsDev_integrable_infDist`,
  `weakBckwdsDev_indicator_setOf_pos_infDist` (generic metric facts).
* `weakBckwdsDevLimitCollarAt_of_core`: the certificate at one time from a core.
* `weakBckwdsDevKernelSeparationLimitCollar_of_children`: (KC) ⇐ (KC-a) + (KC-b) + (KC-c),
  with `B₁ = B_m + B_a`, `A₀ = max A_a A_c`.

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

/-! ## Generic metric facts -/

/-- The complement of `{d(·, A) > 0}` is `closure A` (or everything if `A = ∅`), so the
distance to it is the distance to `A`. -/
theorem weakBckwdsDev_infDist_compl_setOf_pos {Z : Type*} [PseudoMetricSpace Z] (A : Set Z)
    (w : Z) : Metric.infDist w {v | 0 < Metric.infDist v A}ᶜ = Metric.infDist w A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have hU : {v : Z | 0 < Metric.infDist v (∅ : Set Z)}ᶜ = univ := by
      ext v
      simp
    rw [hU, Metric.infDist_empty]
    exact Metric.infDist_zero_of_mem (mem_univ w)
  · have hU : {v : Z | 0 < Metric.infDist v A}ᶜ = closure A := by
      ext v
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
      rw [Metric.mem_closure_iff_infDist_zero hA]
      exact ⟨fun h => le_antisymm h Metric.infDist_nonneg, fun h => h.le⟩
    rw [hU, Metric.infDist_closure]

/-- `d(·, A)` vanishes off `{d(·, A) > 0}`, so its indicator there is itself. -/
theorem weakBckwdsDev_indicator_setOf_pos_infDist {Z : Type*} [PseudoMetricSpace Z]
    (A : Set Z) :
    ({v | 0 < Metric.infDist v A} : Set Z).indicator (fun w => Metric.infDist w A) =
      fun w => Metric.infDist w A := by
  funext w
  by_cases hw : w ∈ ({v | 0 < Metric.infDist v A} : Set Z)
  · exact Set.indicator_of_mem hw _
  · rw [Set.indicator_of_notMem hw]
    simp only [mem_ofPred_eq, not_lt] at hw
    exact (le_antisymm hw Metric.infDist_nonneg).symm

/-- An integrable distance to one point gives an integrable distance to any set. -/
theorem weakBckwdsDev_integrable_infDist {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ] (A : Set Z) (z : Z)
    (hz : Integrable (fun w => dist z w) μ) : Integrable (fun w => Metric.infDist w A) μ := by
  refine Integrable.mono' (hz.add (integrable_const (Metric.infDist z A)))
    (Metric.continuous_infDist_pt A).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
  have h := Metric.infDist_le_infDist_add_dist (x := w) (y := z) (s := A)
  rw [dist_comm] at h
  simp only [Pi.add_apply]
  linarith

/-! ## The certificate from a core -/

/-- **The collar certificate from a core `A`.** With `V = {d_s(·, A) > 0}` and
`ϱ = d_s(·, A)`, the collar inequality is an equality and `V.indicator ϱ = ϱ`. -/
theorem weakBckwdsDevLimitCollarAt_of_core {I : Set ℝ} {R : MetricFlowPair.{u} I}
    {q : R.flow.SpaceTime} {s : R.times} {hs : s ≤ q.time} {c B₂ : ℝ}
    (A : Set (R.flow.Slice s))
    (hiq : Integrable (fun w => Metric.infDist w A) (R.flow.kernel s q.time hs q.point))
    (his : Integrable (fun w => Metric.infDist w A)
      (R.conjugate.probability s : Measure (R.flow.Slice s)))
    (hB : (∫ w, Metric.infDist w A ∂(R.conjugate.probability s : Measure (R.flow.Slice s))) ≤
      B₂)
    (hc : c ≤ ∫ w, Metric.infDist w A ∂(R.flow.kernel s q.time hs q.point)) :
    WeakBckwdsDevLimitCollarAt R q s hs c B₂ := by
  have hV := weakBckwdsDev_infDist_compl_setOf_pos A
  have hind := weakBckwdsDev_indicator_setOf_pos_infDist A
  refine ⟨{v | 0 < Metric.infDist v A}, fun w => Metric.infDist w A,
    fun w _ => (hV w).ge, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hV] using hiq
  · simpa only [hV] using his
  · rw [hind]
    exact hiq
  · simpa only [hV] using hB
  · rw [hind]
    exact hc

/-! ## The core -/

/-- **The core at time `s`**: the points whose Gaussian radius seen from `o` is at most `r₁`.
It contains every point where `K(o; ·) = 0` (in particular every singular point), since
`ρ = 0` there. In the static `ℝⁿ` it is the closed ball `B(0, r₁)`; in the static cone
`C(S¹_θ) × ℝⁿ⁻²` it is the axis together with `{r² + |y|² ≤ r₁² - 4τW}`. -/
def weakBckwdsDevLimitCore {I : Set ℝ} (R : MetricFlowPair.{u} I) (n : ℕ)
    (o : R.flow.SpaceTime) (s : R.times) (r₁ : ℝ) : Set (R.flow.Slice s) :=
  {w | weakBckwdsDevGaussRadius R n o ⟨s, w⟩ ≤ r₁}

/-! ## The children -/

variable (E) in
/-- **Child (KC-a): the collar lower bound against the Gaussian radius** (Bamler III,
`Lem_weak_bckwds_pseudo`, l.7239–7277). Data and hypotheses of (KC). For every `C_y` there are
`r₁, B_a, A₀`, independent of `D'` and of the limit, such that for the singleton point `o` at
time `0` and every `s ∈ [-132, t∞]`,
`∫ ρ(o; s, ·) dν_{q∞; s} - B_a ≤ ∫ d_s(·, 𝒦_s(r₁)) dν_{q∞; s}`.

*Why true.* In the limit, `q∞` lies in a regular component `C(S¹_{θ₁}) × ℝⁿ⁻²` (minus the axis)
with cone radius `r` and static coordinates `y∞`, `|y∞(q∞)| ≤ (n - 2)^{1/2} C_y`. On it,
(F2-a) gives `ρ² = 4τW∞ + r² + |y∞|²`, `W∞ ∈ [-Y, 0]`, so `𝒦 ∩ (component) ⊆ {r ≤ r₂}` with
`r₂ = (r₁² + 528 Y)^{1/2}`, and `ρ ≤ r + |y∞|`. Collar: for `w` in the component with
`r(w) > r₂ + δ`, `d_s(w, 𝒦) ≥ r(w) - r₂ - δ`. A row curve of length `< r(w) - r₂ - δ` from
`ψₖ(w)` to a point near the core stays in a bounded `y`-range, so it crosses the level
`{r = r₂ + δ}` inside a compact part of `ℛ`, where `ψₖ^* gₖ → g` and `|∇r| = 1`; rows are
length spaces. So `ρ - d_s(·, 𝒦) ≤ |y∞| + r₂ + δ` on the component, and `≤ d_s(·, q∞) + ρ(q∞)`
elsewhere, where `ν_{q∞; s}` has Gaussian-small mass. Integrate. No `d_s|ℛ = d_g`, no kernel
lower bound. A reduction to one good time by the heat flow of `1`-Lipschitz functions is
allowed. *Size:* 250–350.

*Model check.* Static `ℝⁿ`: `ρ = |w|`, `𝒦 = B(0, r₁)`, `d(w, 𝒦) = (|w| - r₁)₊ ≥ ρ - r₁`;
`B_a = r₁`. Static cone `C(S¹_θ) × ℝⁿ⁻²`: `d(w, 𝒦) ≥ r(w) - r₂` and `ρ ≤ r + |y|`, so
`B_a = (n - 2)^{1/2} C_y + r₂ + C(n)`. Without `|y(qₖ)| ≤ C_y` it fails (a point near the axis
with large `|y|`), which is why the full data of (KC) are kept. -/
def WeakBckwdsDevLimitCoreCollarStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ r₁ Ba A₀ : ℝ, ∀ D' : ℝ,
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
      (∫ w, weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩
          ∂(Rl.flow.kernel s qlim.time hs qlim.point)) - Ba ≤
        ∫ w, Metric.infDist w (weakBckwdsDevLimitCore Rl n o s r₁)
          ∂(Rl.flow.kernel s qlim.time hs qlim.point)

variable (E) in
/-- **Child (KC-b): the base moment of the distance to the core** (Bamler III,
`Lem_weak_bckwds_pseudo`, l.7186–7199). Row data of (KC). For every `r₁` there is `B₂`,
independent of the slab limit (hence of `D'`), such that along every slab limit, for the
singleton point `o` at time `0` and every `s ∈ [-132, 0]`, `∫ d_s(·, 𝒦_s(r₁)) dν_s ≤ B₂`.

*Why true.* Upper bounds on `d_s` only. On each regular component the radial segment towards the
apex stays in `ℛ` until it meets the core, so `d_s(w, 𝒦) ≤ (r² + |y∞|²)^{1/2}(w)` (`d ≤` length);
the Gaussian form (F2-a) of `ν_s = K(o; ·) dg` on `ℛ`, with `ν_s(𝒮_s) = 0`, bounds
`∫ (r² + |y∞|²)^{1/2} dν_s ≤ (2n · 132)^{1/2} + C(Y)`. If `𝒦 = ∅` (only for `r₁ < 0`) the
integrand is `0`. *Size:* 100–150.

*Model check.* Static `ℝⁿ`: `∫ (|w| - r₁)₊ dν_s ≤ ∫ |w| dν_s ≤ (2n · 132)^{1/2}`. Static cone:
`d(w, 𝒦) ≤ d(w, apex)` and `∫ d(·, apex) dν_s ≤ (2n · 132)^{1/2}`. -/
def WeakBckwdsDevLimitCoreBaseMomentStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ r₁ : ℝ, ∃ B₂ : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
  ∀ s : Rl.times, -132 ≤ (s : ℝ) →
    (∫ w, Metric.infDist w (weakBckwdsDevLimitCore Rl n o s r₁)
      ∂(Rl.conjugate.probability s : Measure (Rl.flow.Slice s))) ≤ B₂

variable (E) in
/-- **Child (KC-c): the far moment of the Gaussian radius** (Bamler III,
`Lem_weak_bckwds_pseudo`, l.7262–7277). Data and hypotheses of (KC). For every `C_y` there are
`B_m, A₀`, independent of `D'` and of the limit, such that for the singleton point `o` at time
`0` and every `s ∈ [-132, t∞]`, `m̄ - B_m ≤ ∫ ρ(o; s, ·) dν_{q∞; s}`.

*Why true.* (i) `m̄ ≤ ρ(q∞) + C_u`: the upper-bound direction (paths in `ℛ` and row-level balls,
`d ≤` length), the content of J633's (S-2u)
`WeakBckwdsDevKernelSeparationLimitMomentUpperStatement`.
(ii) `ρ` is static up to the `4τW∞` term: `ρ(o; s, ·) ≥ (r² + |y∞|²)^{1/2} - (528 Y)^{1/2}`
on `ℛ_s`, and `(r² + |y∞|²)^{1/2}` (distance to the apex) is subharmonic on the flat static
cone region (`n ≥ 2`), the axis being polar; `ν_{q∞; s}` charges `ℛ` only. So
`∫ ρ dν_{q∞; s} ≥ (r² + |y∞|²)^{1/2}(q∞) - (528 Y)^{1/2} - C`, and the `4τW∞` term at `q∞`
costs at most `(8Y)^{1/2}`. Upper bounds on `d` and a mean-value inequality only; no Gaussian
lower bound in terms of `d_s`. *Size:* 200–300 (split (i) / (ii) if needed).

*Model check.* Static `ℝⁿ`: `∫ |w| dν_{q; s} ≥ |q|` and `m̄ ≤ |q| + (2n · 2)^{1/2}`.
Static cone: `∫ (r² + |y|²)^{1/2} dν_{q; s} ≥ (r² + |y|²)^{1/2}(q)` and
`m̄ ≤ r(q) + C(n, θ)`. -/
def WeakBckwdsDevLimitGaussRadiusFarMomentStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ Bm A₀ : ℝ, ∀ D' : ℝ,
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
      mlim - Bm ≤ ∫ w, weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩
        ∂(Rl.flow.kernel s qlim.time hs qlim.point)

/-! ## The glue -/

/-- **(KC) over (KC-a), (KC-b), (KC-c).** Take `r₁, B_a, A_a` from (KC-a), `B₂` from (KC-b)
at that `r₁`, `B_m, A_c` from (KC-c); `B₁ = B_m + B_a`, `A₀ = max A_a A_c`. The point `o` of
the singleton slice at time `0` is constructed once and passed to (KC-a), (KC-b) and (KC-c).
Integrability comes from the proved (S-1). -/
theorem weakBckwdsDevKernelSeparationLimitCollar_of_children
    (hKa : WeakBckwdsDevLimitCoreCollarStatement.{u} E)
    (hKb : WeakBckwdsDevLimitCoreBaseMomentStatement.{u} E)
    (hKc : WeakBckwdsDevLimitGaussRadiusFarMomentStatement.{u} E) :
    WeakBckwdsDevKernelSeparationLimitCollarStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨r₁, Ba, Aa, hA⟩ := hKa n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨B₂, hB⟩ := hKb n hdim h2n Y X D ε y U ψ hrows t ht L hL r₁
  obtain ⟨Bm, Ac, hC⟩ := hKc n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  refine ⟨Bm + Ba, B₂, max Aa Ac, fun D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim h1 h2 h3 h4 h5
    h6 h7 s hs h132 => ?_⟩
  obtain ⟨h0, -⟩ := hlim.2.2.2.2.1
  have hne : Nonempty (Rl.flow.Slice ⟨0, h0⟩) :=
    nonempty_of_isProbabilityMeasure (Rl.conjugate.probability ⟨0, h0⟩ : Measure _)
  let o : Rl.flow.SpaceTime := ⟨⟨0, h0⟩, Classical.choice hne⟩
  have ho : (o.time : ℝ) = 0 := rfl
  have hnes : Nonempty (Rl.flow.Slice s) :=
    nonempty_of_isProbabilityMeasure (Rl.conjugate.probability s : Measure _)
  let z : Rl.flow.Slice s := Classical.choice hnes
  have ha := hA D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim
    (fun k => (le_max_left Aa Ac).trans (h1 k)) h2 h3 h4 h5 h6 h7 o ho s hs h132
  have hc := hC D' ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim
    (fun k => (le_max_right Aa Ac).trans (h1 k)) h2 h3 h4 h5 h6 h7 o ho s hs h132
  have hb := hB ξ hξ hD κ₀ Rl Cr hlim o ho s h132
  obtain ⟨hiq, his⟩ := weakBckwdsDevKernelSeparationLimitIntegrable n hdim h2n Y X D ε y U ψ
    hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim qlim s hs z
  refine weakBckwdsDevLimitCollarAt_of_core (weakBckwdsDevLimitCore Rl n o s r₁)
    (weakBckwdsDev_integrable_infDist _ z hiq) (weakBckwdsDev_integrable_infDist _ z his) hb ?_
  linarith

end RicciFlow.Bamler.Structure
