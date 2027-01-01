/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationCollarSplit

/-! # (KC-b) the base moment of the distance to the core: split over a mass bound (job J679)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199.

Target: (KC-b) `WeakBckwdsDevLimitCoreBaseMomentStatement`
(`WeakBckwdsDevKernelSeparationCollarSplit.lean`, J667): for every `r₁` there is `B₂` with
`∫ d_s(·, 𝒦_s(r₁)) dν_s ≤ B₂` along every slab limit, `s ∈ [-132, 0]`.

**Reduction.** The proved (S-3) `weakBckwdsDevKernelSeparationLimitCentre` gives, at every
`s ∈ [-132, 0]`, a point `z` with `∫ d_s(z, ·) dν_s ≤ C₃` (from `Var(ν_s) ≤ H_n |s|`). If the
closed `C`-neighbourhood `N = {d_s(·, 𝒦) ≤ C}` of the core has `ν_s(N) ≥ c > 0`, then Markov's
inequality puts a point `v ∈ N` with `d_s(z, v) < C₃ / c + 1`, so `d_s(z, 𝒦) ≤ C₃ / c + 1 + C`,
and `∫ d_s(·, 𝒦) dν_s ≤ ∫ d_s(z, ·) dν_s + d_s(z, 𝒦) ≤ C₃ + (C₃ / c + 1) + C`
(`integral_infDist_le_of_neighbourhood_mass`, generic). For `r₁ < 0` the core is empty
(`ρ ≥ 0`), so the integrand is `0`.

Conversely (KC-b) implies the mass bound by Markov (`ν_s(N) ≥ 1/2` with `C = 2B₂`), so the
child below is (KC-b) in its natural mass form: the content left is that the core is not
Gaussian-far from the bulk of `ν_s`.

**Child.** (KC-b-m) `WeakBckwdsDevLimitCoreNeighbourhoodMassStatement`.

**Proved here.** `weakBckwdsDevLimitCore_eq_empty_of_neg`,
`integral_infDist_le_of_neighbourhood_mass`, and the glue
`weakBckwdsDevLimitCoreBaseMoment_of_children`: (KC-b) ⇐ (KC-b-m).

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

/-! ## Generic facts -/

/-- For `r₁ < 0` the core is empty, since the Gaussian radius is a square root. -/
theorem weakBckwdsDevLimitCore_eq_empty_of_neg {I : Set ℝ} (R : MetricFlowPair.{u} I) (n : ℕ)
    (o : R.flow.SpaceTime) (s : R.times) {r₁ : ℝ} (hr : r₁ < 0) :
    weakBckwdsDevLimitCore R n o s r₁ = ∅ := by
  ext w
  simp only [weakBckwdsDevLimitCore, weakBckwdsDevGaussRadius, mem_ofPred_eq,
    mem_empty_iff_false, iff_false, not_le]
  exact hr.trans_le (Real.sqrt_nonneg _)

/-- **Distance to a set from a centre and a neighbourhood mass.** If `∫ d(z, ·) dν ≤ M` and
the closed `C`-neighbourhood of `A` has `ν`-mass at least `c > 0`, then
`∫ d(·, A) dν ≤ M + (M / c + 1) + C`. Markov puts a point of the neighbourhood within
`M / c + 1` of `z`. -/
theorem integral_infDist_le_of_neighbourhood_mass {Z : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (A : Set Z) (z : Z) {M C c : ℝ} (hc : 0 < c)
    (hz : Integrable (fun w => dist z w) ν) (hM : ∫ w, dist z w ∂ν ≤ M)
    (hN : c ≤ ν.real {v | Metric.infDist v A ≤ C}) :
    ∫ w, Metric.infDist w A ∂ν ≤ M + (M / c + 1) + C := by
  have hM0 : 0 ≤ M := (integral_nonneg fun _ => dist_nonneg).trans hM
  have ha : 0 < M / c + 1 := by positivity
  obtain ⟨v, hvN, hva⟩ : ∃ v, Metric.infDist v A ≤ C ∧ dist z v < M / c + 1 := by
    by_contra hcon
    push Not at hcon
    have hsub : {v | Metric.infDist v A ≤ C} ⊆ {v | M / c + 1 ≤ dist z v} :=
      fun v hv => hcon v hv
    have h1 := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun w => (dist_nonneg : 0 ≤ dist z w)) hz (M / c + 1)
    have h2 : ν.real {v | Metric.infDist v A ≤ C} ≤ ν.real {v | M / c + 1 ≤ dist z v} :=
      measureReal_mono hsub
    have h3 : (M / c + 1) * c ≤ M := by nlinarith
    have h4 : (M / c + 1) * c = M + c := by field_simp
    linarith
  have hzA : Metric.infDist z A ≤ M / c + 1 + C := by
    have := Metric.infDist_le_infDist_add_dist (x := z) (y := v) (s := A)
    linarith
  have hle : ∀ w, Metric.infDist w A ≤ dist z w + Metric.infDist z A := by
    intro w
    have := Metric.infDist_le_infDist_add_dist (x := w) (y := z) (s := A)
    rw [dist_comm] at this
    linarith
  calc ∫ w, Metric.infDist w A ∂ν ≤ ∫ w, (dist z w + Metric.infDist z A) ∂ν :=
        integral_mono (weakBckwdsDev_integrable_infDist A z hz) (hz.add (integrable_const _)) hle
    _ = (∫ w, dist z w ∂ν) + Metric.infDist z A := by
        rw [integral_add hz (integrable_const _), integral_const]
        simp
    _ ≤ M + (M / c + 1) + C := by linarith

/-! ## The child -/

variable (E) in
/-- **Child (KC-b-m): the core's neighbourhood carries mass** (Bamler III,
`Lem_weak_bckwds_pseudo`, l.7186–7199). Row data of (KC). For every `r₁ ≥ 0` there are `C` and
`c > 0`, independent of the slab limit (hence of `D'`), such that along every slab limit, for
the singleton point `o` at time `0` and every `s ∈ [-132, 0]`,
`ν_s({d_s(·, 𝒦_s(r₁)) ≤ C}) ≥ c`.

*Why true.* At `s = 0` the slice is `{o}` and `ρ = 0`, so `𝒦 = 𝒳_0` and the mass is `1`. For
`s < 0`: on each regular component the Gaussian form (F2-a) gives `ν_s = K(o; ·) dg` with
`K = (4πτ)^{-n/2} e^{-W - Q/(4τ)}`, `W ∈ [-Y, 0]`, `Q = r² + |y∞|²` the squared distance to the
apex line, so `ρ² = 4τW + Q ≤ Q` and `𝒦 ⊇ {Q ≤ r₁²} ∪ (axis)`. Every point of
`{Q ≤ C²}` is within `C` of the axis (radial segment in `ℛ`, `d ≤ length`), and the Gaussian mass
of `{Q ≤ C²}` at scale `τ ≤ 132` is at least `c(n, Y, L) > 0` (uniform in the cone angle by
`IsRowMaximal`), with `ν_s(𝒮_s) = 0`. Equivalent to (KC-b) given the proved (S-3) (Markov in
both directions). *Size:* 100–150.

*Model check.* Static `ℝⁿ`, pole at `x₀`: `𝒦 ⊇ {x₀}`, `N ⊇ B(x₀, C)`, `ν_s(B(x₀, 1)) ≥ c(n)`
for `|s| ≤ 132` (`C = 1`). Static cone `C(S¹_θ) × ℝⁿ⁻²`: `𝒦 ⊇` axis, `N ⊇ {r ≤ 1}`. For
`r₁ = 0` in `ℝⁿ`, `𝒦 = {x₀}` is `ν_s`-null, so `C > 0` is needed. -/
def WeakBckwdsDevLimitCoreNeighbourhoodMassStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ r₁ : ℝ, 0 ≤ r₁ → ∃ C c : ℝ, 0 < c ∧
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
  ∀ s : Rl.times, -132 ≤ (s : ℝ) →
    c ≤ (Rl.conjugate.probability s : Measure (Rl.flow.Slice s)).real
      {v | Metric.infDist v (weakBckwdsDevLimitCore Rl n o s r₁) ≤ C}

/-! ## The glue -/

/-- **(KC-b) over (KC-b-m).** For `r₁ < 0` the core is empty and `B₂ = 0`. Otherwise take
`C₃` from the proved (S-3), `C, c` from (KC-b-m) at `r₁`, and `B₂ = C₃ + (C₃ / c + 1) + C`;
at each `s` the centre `z` of (S-3) is obtained once and its distance is integrable by the
proved variance bound. -/
theorem weakBckwdsDevLimitCoreBaseMoment_of_children
    (hm : WeakBckwdsDevLimitCoreNeighbourhoodMassStatement.{u} E) :
    WeakBckwdsDevLimitCoreBaseMomentStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL r₁
  rcases lt_or_ge r₁ 0 with hr | hr
  · refine ⟨0, fun ξ hξ hD κ₀ Rl Cr hlim o ho s hs => ?_⟩
    rw [weakBckwdsDevLimitCore_eq_empty_of_neg Rl n o s hr]
    simp [Metric.infDist_empty]
  obtain ⟨C₃, hC₃⟩ :=
    weakBckwdsDevKernelSeparationLimitCentre n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨C, c, hc, hN⟩ := hm n hdim h2n Y X D ε y U ψ hrows t ht L hL r₁ hr
  refine ⟨C₃ + (C₃ / c + 1) + C, fun ξ hξ hD κ₀ Rl Cr hlim o ho s hs => ?_⟩
  obtain ⟨z, hz⟩ := hC₃ ξ hξ hD κ₀ Rl Cr hlim s hs
  have hint := integrable_dist_of_metricVariance_self_ne_top _
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (limitRowSlabLimit_conjugate_variance_le hlim s)) z
  exact integral_infDist_le_of_neighbourhood_mass _ _ z hc hint hz
    (hN ξ hξ hD κ₀ Rl Cr hlim o ho s hs)

end RicciFlow.Bamler.Structure
