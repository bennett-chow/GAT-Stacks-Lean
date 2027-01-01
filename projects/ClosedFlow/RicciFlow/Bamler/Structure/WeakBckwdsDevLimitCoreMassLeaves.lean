/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationKSL1Closed

/-! # (KC-b-m1) and (KC-b-m2): the Gaussian-radius sublevel leaves (job J714)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199.

* (KC-b-m1) `WeakBckwdsDevLimitGaussRadiusSublevelMassStatement` ⇐ (KC-b-m1-a)
  `WeakBckwdsDevLimitGaussRadiusSecondMomentStatement` (a uniform bound on a measurable majorant
  of `ρ²` in `L¹(ν_s)`) by Markov: `weakBckwdsDevLimitGaussRadiusSublevelMass_of_secondMoment`.
* (KC-b-m2) `WeakBckwdsDevLimitGaussRadiusSublevelCoreDistanceStatement` ⇐ (KC-b-m2-a)
  `WeakBckwdsDevLimitGaussRadiusNullAnchorStatement` (every sublevel point is within `C(R)` of
  a point where `ρ = 0`; such a point lies in every core `𝒦_s(r₁)`, `r₁ ≥ 0`):
  `weakBckwdsDevLimitGaussRadiusSublevelCoreDistance_of_nullAnchor`.
* (KC-b-m) and (KC-b) over (KC-b-m1-a) and (KC-b-m2-a).

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1)/(K1-a), CurvBall lemmas, `hstar`, `NashRowOriginalRadius*`, `hDevWA`,
hLim-Gen, CSR, Prop 17.1 or any spine box. No statement uses `d_s|ℛ = d_g`, a single-circle
link, time-shift invariance or `hessTensorAt`.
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

/-! ## (KC-b-m1): Markov over a second-moment bound -/

variable (E) in
/-- **Child (KC-b-m1-a): a uniform second moment of the Gaussian radius** (Bamler III,
`Lem_weak_bckwds_pseudo`, l.7186–7199). Row data of (KC). There is `B`, independent of the slab
limit, such that along every slab limit, for the singleton point `o` at time `0` and every
`s ∈ [-132, 0]`, `ρ(o; s, ·)²` has a measurable majorant `g` with `∫ g dν_s ≤ B`.

*Why true.* `ν_s = ν_{o; s}` (the slice at `0` is `{o}`). Off `ℛ_s` and where `K(o; ·) = 0`,
`ρ = 0`. On `ℛ_s`, `ν_s = K(o; ·) dg_s` and `ρ² = max(4τ f, 0)`, `f = -log((4πτ)^{n/2} K)`,
`τ = -s ≤ 132`. Take `g = 4τ (f + C(Y))` on `ℛ_s ∩ {K > 0}` and `0` elsewhere. The heat kernel
upper bound of the limit (Bamler II, limit of `K ≤ C(Y) τ^{-n/2}`) gives `f ≥ -C(Y)`, so
`g ≥ ρ²`, and `∫ f dν_s = 𝒩_o(τ) + n/2 ≤ n/2` (Nash entropy `≤ 0` passes to the limit, Fatou
with `f + C(Y) ≥ 0`). So `B = 528 (n/2 + C(Y))`. `g` is measurable: `ℛ_s` is open in the slice
and `K(o; ·)` is continuous on it in every regular chart.
*Size:* 150–250; split (i) `ν_s|ℛ_s = K dg_s` (the mass of `𝒮_s` is not needed, `ρ = 0` there),
(ii) `f ≥ -C(Y)` on `ℛ_s` (limit heat kernel upper bound), (iii) `∫ f dν_s ≤ n/2`.

*Model check.* Static `ℝⁿ`: `ρ(w) = |w|`, `ν_s = N(0, 2τ I)`, `∫ ρ² dν_s = 2nτ ≤ 264 n`. -/
def WeakBckwdsDevLimitGaussRadiusSecondMomentStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ B : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
  ∀ s : Rl.times, -132 ≤ (s : ℝ) →
  ∃ g : Rl.flow.Slice s → ℝ≥0∞, Measurable g ∧
    (∀ w, ENNReal.ofReal (weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩ ^ 2) ≤ g w) ∧
    ∫⁻ w, g w ∂(Rl.conjugate.probability s : Measure (Rl.flow.Slice s)) ≤ ENNReal.ofReal B

/-- **Markov for a measurable majorant.** If `ofReal (F²) ≤ g` with `g` measurable and
`∫ g dν ≤ B`, then `ν {F ≤ (2(|B| + 1))^{1/2}} ≥ 1/2`. -/
theorem measureReal_le_sqrt_ge_half_of_lintegral_le {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] (F : Z → ℝ) (g : Z → ℝ≥0∞) (B : ℝ)
    (hg : Measurable g) (hFg : ∀ w, ENNReal.ofReal (F w ^ 2) ≤ g w)
    (hB : ∫⁻ w, g w ∂ν ≤ ENNReal.ofReal B) :
    (1 / 2 : ℝ) ≤ ν.real {w | F w ≤ Real.sqrt (2 * (|B| + 1))} := by
  set R := Real.sqrt (2 * (|B| + 1)) with hRdef
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 2 * (|B| + 1) := Real.sq_sqrt (by positivity)
  have hpos : (0 : ℝ) < R ^ 2 := by rw [hR2]; positivity
  have hsub : {w | F w ≤ R}ᶜ ⊆ {w | ENNReal.ofReal (R ^ 2) ≤ g w} := by
    intro w hw
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hw ⊢
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hFg w)
    exact pow_le_pow_left₀ hR0 hw.le 2
  have hmark := meas_ge_le_lintegral_div (μ := ν) hg.aemeasurable
    (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top
  have hdiv : (∫⁻ w, g w ∂ν) / ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (1 / 2) := by
    refine ENNReal.div_le_of_le_mul (hB.trans ?_)
    rw [← ENNReal.ofReal_mul (by norm_num), hR2]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [le_abs_self B, abs_nonneg B]
  have hc : ν.real {w | F w ≤ R}ᶜ ≤ 1 / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num)
      ((measure_mono hsub).trans (hmark.trans hdiv))
  have hu := measureReal_union_le (μ := ν) {w | F w ≤ R} {w | F w ≤ R}ᶜ
  rw [union_compl_self, probReal_univ] at hu
  linarith

/-- **(KC-b-m1) over (KC-b-m1-a)**: Markov with `R = (2(|B| + 1))^{1/2}` and `c = 1/2`. -/
theorem weakBckwdsDevLimitGaussRadiusSublevelMass_of_secondMoment
    (hM : WeakBckwdsDevLimitGaussRadiusSecondMomentStatement.{u} E) :
    WeakBckwdsDevLimitGaussRadiusSublevelMassStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨B, hB⟩ := hM n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨Real.sqrt (2 * (|B| + 1)), 1 / 2, by norm_num,
    fun ξ hξ hD κ₀ Rl Cr hlim o ho s hs => ?_⟩
  obtain ⟨g, hg, hFg, hint⟩ := hB ξ hξ hD κ₀ Rl Cr hlim o ho s hs
  exact measureReal_le_sqrt_ge_half_of_lintegral_le _ _ g B hg hFg hint

/-! ## (KC-b-m2): a null anchor near every sublevel point -/

variable (E) in
/-- **Child (KC-b-m2-a): a `ρ`-null anchor near every Gaussian-radius sublevel point** (Bamler
III, `Lem_weak_bckwds_pseudo`, l.7186–7199; `Thm_limit_from_almost_cone`, l.5742–5770). Row
data of (KC). For every `R` there is `C`, independent of the slab limit, such that along every
slab limit, for the singleton point `o` at time `0`, every `s ∈ [-132, 0]` and every `w` with
`ρ(o; s, w) ≤ R`, some `w'` with `ρ(o; s, w') = 0` has `d_s(w, w') ≤ C`.

*Why true.* At `s = 0`, `τ = 0` and `ρ ≡ 0`: take `w' = w`. If `w ∉ ℛ` or `K(o; w) = 0`,
`ρ(w) = 0`: take `w' = w`. On `ℛ_s`, `s < 0`, (F2-a) gives `ρ² = max(4τW∞ + Q, 0)` with
`Q = q∞ + |y∞|²` the squared distance to the apex point `a` (`r = 0`, `y∞ = 0`) of the cone
`C(link) × ℝⁿ⁻²`, and `W∞ = 𝒩_o(τ) ∈ [-Y, 0]` (Nash entropy of the Gaussian; `≤ 0` and
`≥ -Y` pass to the limit). At `a`, `ρ = 0`: either `a ∉ ℛ` or `K(o; a) = (4πτ)^{-n/2}e^{-W∞}`
with `W∞ ≤ 0`. The radial segment from `w` to `a` lies in `ℛ` except possibly at `a` and has
`g_s`-length `Q(w)^{1/2} ≤ (R² + 528 Y)^{1/2}`; `d_s ≤` length of curves in `ℛ_s`
(chart chains, `sliceEDist_le`), with closedness at the end point. So
`C = (R² + 528 Y)^{1/2}`. Upper bounds on `d_s` only; no `d_s|ℛ = d_g`. Any number of link
circles is allowed. *Size:* 200–350; split (i) the Gaussian form with `W∞ ∈ [-Y, 0]` and
`Q = q∞ + |y∞|² ≥ 0` (over (F2-a) and the limit Nash entropy), (ii) the unit-speed radial
descent of `Q^{1/2}` in `ℛ_s` (`|∇Q|² = 4Q`, `eq_q_infty_idenitities`) and `d_s ≤` length,
(iii) the end point has `ρ = 0` (completeness of the slice; `ρ = 0` off `ℛ`).

*Model check.* Static `ℝⁿ`: `w' = 0`, `ρ(0) = 0`, `d(w, 0) = |w| = ρ(w) ≤ R`. Static cone
`C(S¹_θ) × ℝⁿ⁻²`, `θ < 2π`: `w'` the apex point (singular, `ρ = 0`),
`d(w, w') = (r² + |y|²)^{1/2} ≤ (R² + 4τ log(2π/θ))^{1/2}`. -/
def WeakBckwdsDevLimitGaussRadiusNullAnchorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ R : ℝ, ∃ C : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
  ∀ s : Rl.times, -132 ≤ (s : ℝ) →
  ∀ w : Rl.flow.Slice s, weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩ ≤ R →
    ∃ w' : Rl.flow.Slice s, weakBckwdsDevGaussRadius Rl n o ⟨s, w'⟩ = 0 ∧ dist w w' ≤ C

/-- **(KC-b-m2) over (KC-b-m2-a)**: a `ρ`-null point lies in every core `𝒦_s(r₁)`, `r₁ ≥ 0`. -/
theorem weakBckwdsDevLimitGaussRadiusSublevelCoreDistance_of_nullAnchor
    (hA : WeakBckwdsDevLimitGaussRadiusNullAnchorStatement.{u} E) :
    WeakBckwdsDevLimitGaussRadiusSublevelCoreDistanceStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL r₁ R hr₁
  obtain ⟨C, hC⟩ := hA n hdim h2n Y X D ε y U ψ hrows t ht L hL R
  refine ⟨C, fun ξ hξ hD κ₀ Rl Cr hlim o ho s hs w hw => ?_⟩
  obtain ⟨w', hw'0, hd⟩ := hC ξ hξ hD κ₀ Rl Cr hlim o ho s hs w hw
  have hmem : w' ∈ weakBckwdsDevLimitCore Rl n o s r₁ := by
    change weakBckwdsDevGaussRadius Rl n o ⟨s, w'⟩ ≤ r₁
    rw [hw'0]
    exact hr₁
  exact (Metric.infDist_le_dist_of_mem hmem).trans hd

/-! ## (KC-b-m) and (KC-b) over the two leaves -/

/-- **(KC-b-m) over (KC-b-m1-a) and (KC-b-m2-a).** -/
theorem weakBckwdsDevLimitCoreNeighbourhoodMass_of_secondMoment_nullAnchor
    (hM : WeakBckwdsDevLimitGaussRadiusSecondMomentStatement.{u} E)
    (hA : WeakBckwdsDevLimitGaussRadiusNullAnchorStatement.{u} E) :
    WeakBckwdsDevLimitCoreNeighbourhoodMassStatement.{u} E :=
  weakBckwdsDevLimitCoreNeighbourhoodMass_of_children
    (weakBckwdsDevLimitGaussRadiusSublevelMass_of_secondMoment hM)
    (weakBckwdsDevLimitGaussRadiusSublevelCoreDistance_of_nullAnchor hA)

/-- **(KC-b) over (KC-b-m1-a) and (KC-b-m2-a).** -/
theorem weakBckwdsDevLimitCoreBaseMoment_of_secondMoment_nullAnchor
    (hM : WeakBckwdsDevLimitGaussRadiusSecondMomentStatement.{u} E)
    (hA : WeakBckwdsDevLimitGaussRadiusNullAnchorStatement.{u} E) :
    WeakBckwdsDevLimitCoreBaseMomentStatement.{u} E :=
  weakBckwdsDevLimitCoreBaseMoment_of_sublevel
    (weakBckwdsDevLimitGaussRadiusSublevelMass_of_secondMoment hM)
    (weakBckwdsDevLimitGaussRadiusSublevelCoreDistance_of_nullAnchor hA)

end RicciFlow.Bamler.Structure
