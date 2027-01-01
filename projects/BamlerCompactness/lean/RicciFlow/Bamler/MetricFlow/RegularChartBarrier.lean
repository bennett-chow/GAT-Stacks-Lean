/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesRegularChart
import RicciFlow.Analysis.Parabolic.JointHeatBarrier
import RicciFlow.Geometry.Metric.ExplicitPathLength
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.CurvatureDerivativeBounds

/-!
# The chart heat barrier and Claim 9.19.1

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Lemma 9.19 (`Lem_HK_regular_weak`), Claim 9.19.1 (TeX l.5208–5228); blueprint bp919, checkpoint
CP2, stage 1.

## The chart barrier (the K-Prop, now discharged)

`ChartHeatBarrierExists` is the localized form of Bamler I (*Entropy, heat kernel bounds and
Ricci flow*, arXiv:2008.07093v3) Lemma 9.13 (`Lem_subsolution`), in the actual-Ricci scope of the
approved Codex correction C9limited, whose closed-manifold formalization is
`RicciFlow.Bamler.Transport.exists_local_heat_cutoff_on_ordinaryNeighborhood`. It is a named
`Prop` (the K-Prop of CP2 stage 1), stated here and not proved in this file. It is discharged by
the theorem `chartHeatBarrierExists` (`RegularChartBarrierDischarge`, CP2 stage 2), which removes
`[CompactSpace M]` from the Bamler I barrier chain (gap G1 of the blueprint, closed). Its shape is
the template's:
- universal constants `0 < c₁ ≤ c₀ < 1` depending only on `(n, α, K)`, chosen before the
  manifold, the flow, the scale, the slab and the centre; additionally `c₀ < α / 2`, which the
  template's constants satisfy (`c₀ = min (α/2) 1 · e^{-K} / 2 ≤ α / 4`);
- the same barrier, viscosity, continuity, `[0, 1]`-bound, moving-support and plateau clauses;
- one added clause (S-PAIR L3): `u` is locally Lipschitz in every chart on the open slab,
  `(a, b) × interior (target)`. The localized barrier `localHeatBarrier` satisfies it (IC-44,
  `locallyLipschitzOn_chart_localHeatBarrier_of_ball`); the template does not state it.

It differs from the template in exactly two ways:
- **localization (F5, G1):** `M` need not be compact or connected; only the closure of the
  terminal ball `B_{g_b}(O, α r)` is assumed compact (a relatively compact parabolic
  neighbourhood, as inside a regular chart);
- **short slabs (F1):** the slab `[a, b]` has any duration `0 < b - a ≤ r²`, not exactly `r²`.
  Durations `≤ A ρ²` reduce to this with `r = √A ρ` (done in the proof of Claim 9.19.1).

The model is `𝓡 n`, `n ≥ 1`, the model of regular charts (`n = 0` is excluded by the Bamler I
barrier, as in the template's `NeZero (finrank)`).

The K-Prop mentions neither metric flows, nor heat kernels, conjugate heat flows or masses, so
it cannot imply Claim 9.19.1 or Lemma 9.19 by itself.

## Claim 9.19.1 (intermediate reduction)

`RegularChart.exists_mul_measure_image_ball_le_initial_of_pairing`: for `n ≥ 1` and `A` there
are `0 < c₁ ≤ c₀ < 1/10`, depending only on `(n, A)`, such that for every regular chart `φ` of
dimension `n`, `t₁ ≤ t₂` in its interval, `0 < ρ` with `t₂ - t₁ ≤ A ρ²` (any duration, F1), the
closure of `B_{g_{t₂}}(p, ρ)` compact and `|Rm| ≤ ρ⁻²` on `P(p; ρ, -(t₂ - t₁))`, every conjugate
heat flow `μ` over `[t₁, t₂)` and every `q ∈ B_{g_{t₂}}(p, ρ/2)`:
- `B_{g_s}(q, c₀ρ) ⊆ B_{g_{t₂}}(q, ρ/10)` for `s ∈ [t₁, t₂]`;
- `c₁ μ_t(φ_t(B_{g_t}(q, c₁ρ))) ≤ μ_{t₁}(φ_{t₁}(B_{g_{t₁}}(q, c₀ρ)))` for `t ∈ [t₁, t₂)`.

It is an intermediate reduction with two explicit inputs: the K-Prop and the pairing
monotonicity `t ↦ ∫ u_t v_t dg_t` nonincreasing on slabs of the chart, for continuous, compactly
supported, chart-Lipschitz barrier subsolutions `u` and nonnegative solutions `v` of `□* v = 0`
(the step `d/dt ∫ u dμ ≤ 0` of the paper, blueprint nodes B2/B3, gaps G3/G7). Both inputs are
now proved: the K-Prop by `chartHeatBarrierExists` (`RegularChartBarrierDischarge`), the pairing
hypothesis by the integration lead's `RegularChart.antitoneOn_integral_mul_of_locallyLipschitz`
(IC-47, `LipschitzPairingRegularChart`). The final form of Claim 9.19.1 is
`RegularChart.exists_mul_measure_image_ball_le_initial` (`RegularChartBarrierPairing`), which is
unconditional.

Proof: the K-Prop at `r = √A' ρ`, `A' = max A 1`, `α = 1 / (5 √A')`, `K = n² A'`, centre `q`;
the curvature bound gives the Ricci bound through `|Ric| ≤ n² |Rm|` (blueprint node D2,
`sqrt_normSq0S_ricciAt_toSolutionOn_le`); the conjugate density `v` of `μ`
(`RegularChart.exists_conjugateDensity`, Theorem 9.12(d)); the CP1 transfer
`RegularChart.measure_image_slice` reads `μ_t(φ_t(B)) = ∫_B v_t dg_t`; then
`μ_{t₁}(B(c₀ρ)) ≥ ∫ u_{t₁} v_{t₁} ≥ ∫ u_t v_t ≥ c₁ μ_t(B(c₁ρ))`. Times of the chart are
left-accumulation times since `n ≥ 1` (`isLeftAccumulationTime_of_dim_ne_zero`). The case
`t₁ = t₂` is trivial.

Encoding: as in the blueprint (§1.5), the chart ball `B_{g'_{t₂}}(p, ρ)` replaces the
`R`-ball `B_{g_{t₂}}(x, ρ)`; the image of a chart ball is contained in the corresponding ball of
`d_t` (`RegularChart.edist_slice_le_riemannianEDistOf`). Under the compact-closure hypothesis the
chart balls of the Claim are the length-metric balls of `R_t` of the paper (a remark recorded at
`RegularChart.exists_mul_measure_image_ball_le_initial`).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic (IsBarrierHeatSubsolutionOn
  IsViscosityHeatSubsolutionOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

attribute [local instance] borelOf

section Barrier

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- **The chart heat barrier (the K-Prop)**: the localized form of Bamler I
(arXiv:2008.07093v3) Lemma 9.13 (HK `Lem_subsolution`), with the approved Codex correction
C9limited (actual Ricci flows only). Its closed-manifold formalization is
`RicciFlow.Bamler.Transport.exists_local_heat_cutoff_on_ordinaryNeighborhood`; this `Prop` has
the same shape, with `[CompactSpace M]` and connectedness replaced by compactness of the closure
of the terminal ball (blueprint F5, gap G1: compactness removal) and the slab of duration
exactly `r²` replaced by any slab of duration `≤ r²` (blueprint F1), and with one added clause
(S-PAIR L3): `u` is locally Lipschitz in every chart on the open slab. It is discharged by the
theorem `chartHeatBarrierExists` (`RegularChartBarrierDischarge`). It stays an explicit premise
only of the intermediate reduction
`RegularChart.exists_mul_measure_image_ball_le_initial_of_pairing`; the final form
`RegularChart.exists_mul_measure_image_ball_le_initial` no longer mentions it.

For `n ≥ 1`, `α > 0`, `K ≥ 0` there are `0 < c₁ ≤ c₀ < 1`, `c₀ < α / 2`, such that: for every
Hausdorff σ-compact `n`-manifold `M`, every DifferentialGeometry Ricci flow `S`, every slab
`[a, b]` with `0 < b - a ≤ r²`, every centre `O` with `B_{g_b}(O, α r)` relatively compact and
`|Ric| ≤ K r⁻²` on `B_{g_b}(O, α r) × [a, b]`, there is a continuous `u` with `0 ≤ u ≤ 1`,
`□ u ≤ 0` in the barrier and viscosity senses on `[a, b]`, `u` locally Lipschitz on
`(a, b) × interior (target)` in every chart, `supp u_s` compact inside
`B_{g_s}(O, c₀ r) ⊆ B_{g_b}(O, α r / 2)`, and `u_s ≥ c₁` on `B_{g_s}(O, c₁ r)`. -/
def ChartHeatBarrierExists : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ α K : ℝ, 0 < α → 0 ≤ K →
    ∃ c₀ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ c₀ ∧ c₀ < 1 ∧ c₀ < α / 2 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
        {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 n) (M := M) D), IsSolutionOn S →
        ∀ {a b r : ℝ}, 0 < r → a < b → b - a ≤ r ^ 2 →
          Icc a b ⊆ D.carrier → Ioo a b ⊆ D.regular →
          MetricFamilyLocallySmoothOn S.base.metric a b → ∀ O : M,
          IsCompact (closure
            {y | riemannianEDistOf (S.base.metric b) O y < ENNReal.ofReal (α * r)}) →
          (∀ s ∈ Icc a b, ∀ y : M,
            riemannianEDistOf (S.base.metric b) O y < ENNReal.ofReal (α * r) →
              Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤
                K / r ^ 2) →
          ∃ u : ℝ → M → ℝ,
            IsBarrierHeatSubsolutionOn S.base.metric u a b ∧
            ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ) ∧
            (∀ s ∈ Icc a b, ∀ y, u s y ∈ Icc 0 1) ∧
            IsViscosityHeatSubsolutionOn S.base.metric u a b ∧
            (∀ x : M, LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt (𝓡 n) x).target)
              (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
                u z.1 ((extChartAt (𝓡 n) x).symm z.2))) ∧
            ∀ s ∈ Icc a b,
              IsCompact (tsupport (u s)) ∧
              tsupport (u s) ⊆
                {y | riemannianEDistOf (S.base.metric s) O y < ENNReal.ofReal (c₀ * r)} ∧
              {y | riemannianEDistOf (S.base.metric s) O y < ENNReal.ofReal (c₀ * r)} ⊆
                {y | riemannianEDistOf (S.base.metric b) O y < ENNReal.ofReal (α / 2 * r)} ∧
              ∀ y, riemannianEDistOf (S.base.metric s) O y < ENNReal.ofReal (c₁ * r) →
                c₁ ≤ u s y

/-- **`|Ric| ≤ n² |Rm|`** (blueprint node D2) for the DifferentialGeometry solution data of a
metric family on an `n`-manifold: the Ricci norm in the hypothesis of `ChartHeatBarrierExists`
is controlled by the curvature norm `curvDerivNorm 0` of the Lemma 9.19 hypotheses. -/
theorem sqrt_normSq0S_ricciAt_toSolutionOn_le {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) (D : RealTimeInterval) (s : ℝ) (y : M) :
    Real.sqrt (Tensor0SBundle.normSq0S (g s) y 2
        ((RicciFlow.Geometry.toSolutionOn g D).ricciAt s y)) ≤
      (n : ℝ) ^ 2 * CheegerGromovCompactness.curvDerivNorm 0 (g s) y := by
  have h := CheegerGromovCompactness.sqrt_normSq0S_ricCovTower_le_curvDerivNorm (g s) 0 y
  rw [finrank_euclideanSpace_fin] at h
  have hn : Real.sqrt ((n : ℝ) ^ (2 + 0 + 2)) = (n : ℝ) ^ 2 := by
    rw [show (2 + 0 + 2 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sqrt_sq (by positivity)]
  rw [hn] at h
  exact h

end Barrier

section Claim

/-- A closed-slab barrier subsolution restricts to every initial subslab. -/
private theorem isBarrierHeatSubsolutionOn_of_le {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {u : ℝ → M → ℝ} {a b b' : ℝ}
    (h : IsBarrierHeatSubsolutionOn g u a b) (hb : b' ≤ b) :
    IsBarrierHeatSubsolutionOn g u a b' := by
  intro t ht x
  obtain ⟨v, V, hV, hxV, hreg, hcontact, hlower, hheat⟩ := h t ⟨ht.1, ht.2.trans hb⟩ x
  refine ⟨v, V, hV, hxV, hreg, hcontact, hlower.filter_mono (nhdsWithin_mono (t, x) ?_), hheat⟩
  exact fun p hp => ⟨hp.1, hp.2.trans hb⟩

/-- **Claim 9.19.1, intermediate reduction** (Bamler, Inventiones 2023, proof of Lemma 9.19,
TeX l.5208–5228, with the corrections F1 (any duration `≤ A ρ²`) and F2 (constants depend on
`n`)). It takes two explicit inputs, the chart barrier `ChartHeatBarrierExists` (Bamler I
Lemma 9.13 localized) and a pairing hypothesis on `φ`. Both are now proved: the barrier by the
theorem `chartHeatBarrierExists`, the pairing by the integration lead's
`RegularChart.antitoneOn_integral_mul_of_locallyLipschitz` (IC-47). The final form
`RegularChart.exists_mul_measure_image_ball_le_initial` is unconditional.

For `n ≥ 1` and `A` there are `0 < c₁ ≤ c₀ < 1/10`, depending only on `(n, A)`, with the
following property. Let `φ` be a regular chart of dimension `n`, `t₁ ≤ t₂` times of its
interval, `0 < ρ`, `t₂ - t₁ ≤ A ρ²`, the closure of `B_{g_{t₂}}(p, ρ)` compact and `|Rm| ≤ ρ⁻²`
on `P(p; ρ, -(t₂ - t₁))`. Let `μ` be a conjugate heat flow over `[t₁, t₂)` and
`q ∈ B_{g_{t₂}}(p, ρ/2)`. Then `B_{g_s}(q, c₀ρ) ⊆ B_{g_{t₂}}(q, ρ/10)` for `s ∈ [t₁, t₂]`, and
`c₁ μ_t(φ_t(B_{g_t}(q, c₁ρ))) ≤ μ_{t₁}(φ_{t₁}(B_{g_{t₁}}(q, c₀ρ)))` for `t ∈ [t₁, t₂)`.

The hypothesis on `φ` before `p` is the **pairing hypothesis**, not a second K-Prop: on every
slab `[a, b]` of the chart, for a continuous barrier subsolution `u` with values in `[0, 1]`,
locally Lipschitz in every chart on `(a, b) × interior (target)` and supported in a fixed
compact set, and a nonnegative classical solution `w` of `□* w = 0`, the pairing
`s ↦ ∫ u_s w_s dg_s` is nonincreasing. It is the theorem
`RegularChart.antitoneOn_integral_mul_of_locallyLipschitz` (IC-47), whose premises are exactly
these, in this order; the proof uses it only for the barrier of the K-Prop (restricted to an
initial subslab) and the conjugate density of `μ`. -/
theorem RegularChart.exists_mul_measure_image_ball_le_initial_of_pairing
    (hK : ChartHeatBarrierExists.{u}) (n : ℕ) (hn : n ≠ 0) (A : ℝ) :
    ∃ c₀ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ c₀ ∧ c₀ < 1 / 10 ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (φ : F.RegularChart), φ.dim = n →
      (∀ a b : ℝ, a < b → Icc a b ⊆ φ.times → ∀ u w : ℝ → φ.Carrier → ℝ,
        IsBarrierHeatSubsolutionOn φ.metric u a b →
        ContinuousOn (fun z : ℝ × φ.Carrier => u z.1 z.2) (Icc a b ×ˢ univ) →
        (∀ s ∈ Icc a b, ∀ y, u s y ∈ Icc 0 1) →
        IsViscosityHeatSubsolutionOn φ.metric u a b →
        (∀ α : φ.Carrier,
          LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt (𝓡 φ.dim) α).target)
            (fun z : ℝ × EuclideanSpace ℝ (Fin φ.dim) =>
              u z.1 ((extChartAt (𝓡 φ.dim) α).symm z.2))) →
        (∃ C : Set φ.Carrier, IsCompact C ∧ ∀ s ∈ Icc a b, tsupport (u s) ⊆ C) →
        IsConjugateHeatOn φ.metric a b w → (∀ s ∈ Icc a b, ∀ y, 0 ≤ w s y) →
        AntitoneOn (fun s => ∫ y, u s y * w s y
          ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)) (Icc a b)) →
      ∀ (p : φ.Carrier) {t₁ t₂ ρ : ℝ} (h₁ : t₁ ∈ φ.times) (h₂ : t₂ ∈ φ.times), t₁ ≤ t₂ →
        0 < ρ → t₂ - t₁ ≤ A * ρ ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal ρ}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ ρ (-(t₂ - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (ρ ^ 2)⁻¹) →
        ∀ (hJ : Ico t₁ t₂ ⊆ I) (μ : (F.restrict hJ).ConjugateHeatFlow) (q : φ.Carrier),
          riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal (ρ / 2) →
          (∀ s ∈ Icc t₁ t₂,
            {y | riemannianEDistOf (φ.metric s) q y < ENNReal.ofReal (c₀ * ρ)} ⊆
              {y | riemannianEDistOf (φ.metric t₂) q y < ENNReal.ofReal (ρ / 10)}) ∧
          ∀ (t : ℝ) (ht : t ∈ Ico t₁ t₂),
            ENNReal.ofReal c₁ * (μ.probability ⟨t, ht⟩).toMeasure
                (φ.slice ⟨t, φ.ordConnected_times.out h₁ h₂ (Ico_subset_Icc_self ht)⟩ ''
                  {y | riemannianEDistOf (φ.metric t) q y < ENNReal.ofReal (c₁ * ρ)}) ≤
              (μ.probability ⟨t₁, left_mem_Ico.2 (ht.1.trans_lt ht.2)⟩).toMeasure
                (φ.slice ⟨t₁, h₁⟩ ''
                  {y | riemannianEDistOf (φ.metric t₁) q y < ENNReal.ofReal (c₀ * ρ)}) := by
  classical
  -- the constants: `r = σ ρ` with `σ = √A'`, `A' = max A 1`, `α = 1/(5σ)`, `K = n² A'`
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = max A 1 := ⟨_, rfl⟩
  have hA'1 : 1 ≤ A' := hA' ▸ le_max_right _ _
  have hAA' : A ≤ A' := hA' ▸ le_max_left _ _
  have hA'0 : 0 < A' := one_pos.trans_le hA'1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.sqrt A' := ⟨_, rfl⟩
  have hσ1 : 1 ≤ σ := hσ ▸ Real.one_le_sqrt.2 hA'1
  have hσ0 : 0 < σ := one_pos.trans_le hσ1
  have hσsq : σ ^ 2 = A' := hσ ▸ Real.sq_sqrt hA'0.le
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 / (5 * σ) := ⟨_, rfl⟩
  have hα0 : 0 < α := hα ▸ by positivity
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (n : ℝ) ^ 2 * A' := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hKdef ▸ by positivity
  obtain ⟨c₀, c₁, hc₁, hc₁₀, -, hc₀α, hbar⟩ := hK n hn α K hα0 hK0
  have hc₀ : 0 < c₀ := hc₁.trans_le hc₁₀
  have hασ : α / 2 * σ = 1 / 10 := by
    rw [hα]
    field_simp
    ring
  have hc₀σ : c₀ * σ < 1 / 10 :=
    (mul_lt_mul_of_pos_right hc₀α hσ0).trans_eq hασ
  refine ⟨c₀ * σ, c₁, hc₁, hc₁₀.trans (le_mul_of_one_le_right hc₀.le hσ1), hc₀σ, ?_⟩
  intro I F φ hdim hpair p t₁ t₂ ρ h₁ h₂ h₁₂ hρ hT hcpt hcurv hJ μ q hq
  subst hdim
  rcases h₁₂.lt_or_eq with hlt | heq
  swap
  · -- the degenerate slab `t₁ = t₂`
    subst heq
    refine ⟨fun s hs y hy => ?_, fun t ht => absurd (ht.1.trans_lt ht.2) (lt_irrefl _)⟩
    obtain rfl : s = t₁ := le_antisymm hs.2 hs.1
    refine hy.trans_le (ENNReal.ofReal_le_ofReal ?_)
    nlinarith
  -- the scale and the radii
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = σ * ρ := ⟨_, rfl⟩
  have hr : 0 < r := hrdef ▸ mul_pos hσ0 hρ
  have hαr : α * r = ρ / 5 := by
    rw [hrdef, hα]
    field_simp
  have hα2r : α / 2 * r = ρ / 10 := by
    rw [hrdef, ← mul_assoc, hασ]
    ring
  have hα2r' : α / 2 * r ≤ α * r := by nlinarith
  have hc₀r : c₀ * σ * ρ = c₀ * r := by rw [hrdef, mul_assoc]
  have hc₁r : c₁ * ρ ≤ c₁ * r := by
    rw [hrdef]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hρ.le hσ1) hc₁.le
  have hdur : t₂ - t₁ ≤ r ^ 2 := by
    rw [hrdef, mul_pow, hσsq]
    exact hT.trans (mul_le_mul_of_nonneg_right hAA' (sq_nonneg ρ))
  -- the terminal `α r`-ball around `q` lies in `B_{g_{t₂}}(p, ρ)`
  have hball : ∀ y, riemannianEDistOf (φ.metric t₂) q y < ENNReal.ofReal (α * r) →
      riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal ρ := by
    intro y hy
    rw [hαr] at hy
    calc riemannianEDistOf (φ.metric t₂) p y
        ≤ riemannianEDistOf (φ.metric t₂) p q + riemannianEDistOf (φ.metric t₂) q y :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 5) := ENNReal.add_lt_add hq hy
      _ = ENNReal.ofReal (ρ / 2 + ρ / 5) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal (by linarith)
  have hcpt' : IsCompact (closure
      {y | riemannianEDistOf (φ.metric t₂) q y < ENNReal.ofReal (α * r)}) :=
    hcpt.of_isClosed_subset isClosed_closure (closure_mono fun y hy => hball y hy)
  -- the curvature bound gives the Ricci bound of the K-Prop (`|Ric| ≤ n² |Rm|`)
  have hRic : ∀ s ∈ Icc t₁ t₂, ∀ y : φ.Carrier,
      riemannianEDistOf (φ.metric t₂) q y < ENNReal.ofReal (α * r) →
        Real.sqrt (Tensor0SBundle.normSq0S (φ.metric s) y 2
          ((RicciFlow.Geometry.toSolutionOn φ.metric
            (RealTimeInterval.closed t₁ t₂ hlt.le)).ricciAt s y)) ≤ K / r ^ 2 := by
    intro s hs y hy
    have hz : (s, y) ∈ StdParabolic.parabolicNbhd φ.metric p t₂ ρ (-(t₂ - t₁)) := by
      refine ⟨?_, hball y hy⟩
      rw [show t₂ + -(t₂ - t₁) = t₁ by ring, uIcc_of_ge h₁₂]
      exact hs
    have hc : CheegerGromovCompactness.curvDerivNorm 0 (φ.metric s) y ≤ (ρ ^ 2)⁻¹ :=
      hcurv (s, y) hz
    have hD2 := sqrt_normSq0S_ricciAt_toSolutionOn_le φ.metric
      (RealTimeInterval.closed t₁ t₂ hlt.le) s y
    have hKr : (φ.dim : ℝ) ^ 2 * (ρ ^ 2)⁻¹ = K / r ^ 2 := by
      rw [hKdef, hrdef, mul_pow, hσsq]
      field_simp
    refine hD2.trans ?_
    rw [← hKr]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  -- the barrier
  obtain ⟨u, hub, huc, hu01, huv, hLip, hus⟩ := hbar φ.Carrier
    (RicciFlow.Geometry.toSolutionOn φ.metric (RealTimeInterval.closed t₁ t₂ hlt.le))
    (φ.isSolutionOn_closed h₁ h₂ hlt) hr hlt hdur subset_rfl subset_rfl
    (φ.isRicciFlowOn.locallySmooth t₁ h₁ t₂ h₂ hlt.le) q hcpt' hRic
  have hsupp : ∀ s ∈ Icc t₁ t₂, ∀ y, u s y ≠ 0 →
      riemannianEDistOf (φ.metric s) q y < ENNReal.ofReal (c₀ * r) := fun s hs y hy =>
    (hus s hs).2.1 (subset_tsupport _ hy)
  refine ⟨fun s hs y hy => ?_, fun t ht => ?_⟩
  · -- the moving balls stay in `B_{g_{t₂}}(q, ρ/10)`
    rw [hc₀r] at hy
    have h := (hus s hs).2.2.1 hy
    rwa [hα2r] at h
  -- the conjugate density of `μ` and the integral transfer
  have := borelSpace_borelOf φ.Carrier
  have : LocallyCompactSpace φ.Carrier := Manifold.locallyCompact_of_finiteDimensional (𝓡 φ.dim)
  obtain ⟨v, hv0, hvμ, hveq⟩ := φ.exists_conjugateDensity hJ ordConnected_Ico μ
  have hφt : ∀ τ ∈ Ico t₁ t₂, τ ∈ φ.times := fun τ hτ =>
    φ.ordConnected_times.out h₁ h₂ (Ico_subset_Icc_self hτ)
  have hlater : ∀ τ ∈ Ico t₁ t₂, ∃ r', r' ∈ Ico t₁ t₂ ∧ r' ∈ φ.times ∧ τ < r' := by
    intro τ hτ
    have hm : (τ + t₂) / 2 ∈ Ico t₁ t₂ := ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.2]⟩
    exact ⟨(τ + t₂) / 2, hm, hφt _ hm, by linarith [hτ.2]⟩
  have hv0' : ∀ τ ∈ Ico t₁ t₂, ∀ y, 0 ≤ v τ y := fun τ hτ =>
    hv0 τ hτ (hφt τ hτ) (hlater τ hτ)
  have hmass : ∀ τ (hτ : τ ∈ Ico t₁ t₂) (B : Set φ.Carrier), MeasurableSet B →
      (μ.probability ⟨τ, hτ⟩).toMeasure (φ.slice ⟨τ, hφt τ hτ⟩ '' B) =
        ∫⁻ y in B, ENNReal.ofReal (v τ y)
          ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric τ) := fun τ hτ B hB =>
    RegularChart.measure_image_slice (hφt τ hτ)
      (φ.isLeftAccumulationTime_of_dim_ne_zero hn (hφt τ hτ) q)
      (hvμ τ hτ (hφt τ hτ) (hlater τ hτ)) hB
  have hballm : ∀ s R : ℝ, MeasurableSet
      {y | riemannianEDistOf (φ.metric s) q y < ENNReal.ofReal R} := fun s R =>
    (isOpen_lt (continuous_riemannianEDistOf (φ.metric s) q) continuous_const).measurableSet
  -- the slices of `u` and `v` are continuous
  have hucont : ∀ τ ∈ Icc t₁ t₂, Continuous (u τ) := fun τ hτ =>
    huc.comp_continuous (Continuous.prodMk_right τ) fun y => ⟨hτ, mem_univ y⟩
  have hvcont : ∀ τ ∈ Ico t₁ t₂, Continuous (v τ) := fun τ hτ =>
    ((hveq τ τ hτ (hφt τ hτ) hτ (hφt τ hτ) (hlater τ hτ) le_rfl).sliceSmooth τ
      ⟨le_rfl, le_rfl⟩).continuous
  -- the pairing `X_τ = ∫ u_τ v_τ dg_τ`, as a lower integral
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ≥0∞, X = fun τ => ∫⁻ y, ENNReal.ofReal (u τ y * v τ y)
      ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric τ) := ⟨_, rfl⟩
  have hX_le : ∀ τ (hτ : τ ∈ Ico t₁ t₂) (B : Set φ.Carrier), MeasurableSet B →
      (∀ y, u τ y ≠ 0 → y ∈ B) →
      X τ ≤ (μ.probability ⟨τ, hτ⟩).toMeasure (φ.slice ⟨τ, hφt τ hτ⟩ '' B) := by
    intro τ hτ B hB hB'
    rw [hmass τ hτ B hB, ← lintegral_indicator hB, hX]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hv0' τ hτ y)
        (hu01 τ (Ico_subset_Icc_self hτ) y).2)
    · rw [indicator_of_notMem hy]
      have hu0 : u τ y = 0 := by
        by_contra h
        exact hy (hB' y h)
      simp [hu0]
  have hX_fin : ∀ τ ∈ Ico t₁ t₂, X τ ≠ ⊤ := fun τ hτ =>
    (((hX_le τ hτ univ MeasurableSet.univ fun _ _ => mem_univ _).trans
      prob_le_one).trans_lt ENNReal.one_lt_top).ne
  have hXreal : ∀ τ ∈ Ico t₁ t₂, ∫ y, u τ y * v τ y
      ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric τ) = (X τ).toReal := by
    intro τ hτ
    rw [hX]
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => mul_nonneg
        (hu01 τ (Ico_subset_Icc_self hτ) y).1 (hv0' τ hτ y))
      ((hucont τ (Ico_subset_Icc_self hτ)).mul (hvcont τ hτ)).aestronglyMeasurable
  have ht₁ : t₁ ∈ Ico t₁ t₂ := left_mem_Ico.2 hlt
  -- (1) the initial mass bounds the initial pairing
  have h1 : X t₁ ≤ (μ.probability ⟨t₁, ht₁⟩).toMeasure (φ.slice ⟨t₁, h₁⟩ ''
      {y | riemannianEDistOf (φ.metric t₁) q y < ENNReal.ofReal (c₀ * σ * ρ)}) := by
    refine hX_le t₁ ht₁ _ (hballm _ _) fun y hy => ?_
    change riemannianEDistOf (φ.metric t₁) q y < ENNReal.ofReal (c₀ * σ * ρ)
    rw [hc₀r]
    exact hsupp t₁ (left_mem_Icc.2 hlt.le) y hy
  -- (2) the pairing is nonincreasing: the explicit pairing hypothesis `hpair`
  have h2 : X t ≤ X t₁ := by
    rcases ht.1.lt_or_eq with htt | htt
    · have hsub : ∀ s ∈ Icc t₁ t, s ∈ Icc t₁ t₂ := fun s hs => ⟨hs.1, hs.2.trans ht.2.le⟩
      have hsub' : ∀ s ∈ Icc t₁ t, s ∈ Ico t₁ t₂ := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hC : ∀ s ∈ Icc t₁ t, tsupport (u s) ⊆ closure
          {y | riemannianEDistOf (φ.metric t₂) q y < ENNReal.ofReal (α * r)} :=
        fun s hs => ((hus s (hsub s hs)).2.1.trans (hus s (hsub s hs)).2.2.1).trans
          fun y hy => subset_closure (hy.trans_le (ENNReal.ofReal_le_ofReal hα2r'))
      have hanti := hpair t₁ t htt (fun s hs => φ.ordConnected_times.out h₁ h₂ (hsub s hs))
        u v (isBarrierHeatSubsolutionOn_of_le hub ht.2.le)
        (huc.mono (prod_mono (Icc_subset_Icc_right ht.2.le) subset_rfl))
        (fun s hs => hu01 s (hsub s hs)) (fun τ hτ => huv τ ⟨hτ.1, hτ.2.trans ht.2.le⟩)
        (fun x => (hLip x).mono (prod_mono (Ioo_subset_Ioo_right ht.2.le) subset_rfl))
        ⟨_, hcpt', hC⟩ (hveq t₁ t ht₁ h₁ ht (hφt t ht) (hlater t ht) ht.1)
        (fun s hs => hv0' s (hsub' s hs))
      have h := hanti (left_mem_Icc.2 htt.le) (right_mem_Icc.2 htt.le) htt.le
      change ∫ y, u t y * v t y ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) ≤
        ∫ y, u t₁ y * v t₁ y ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t₁) at h
      rw [hXreal t ht, hXreal t₁ ht₁] at h
      exact (ENNReal.toReal_le_toReal (hX_fin t ht) (hX_fin t₁ ht₁)).1 h
    · rw [htt]
  -- (3) the plateau bounds the final mass by the pairing
  have h3 : ENNReal.ofReal c₁ * (μ.probability ⟨t, ht⟩).toMeasure (φ.slice ⟨t, hφt t ht⟩ ''
      {y | riemannianEDistOf (φ.metric t) q y < ENNReal.ofReal (c₁ * ρ)}) ≤ X t := by
    rw [hmass t ht _ (hballm _ _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hX]
    refine (setLIntegral_mono' (hballm _ _) fun y hy => ?_).trans
      (setLIntegral_le_lintegral _ _)
    have hcy : c₁ ≤ u t y := (hus t (Ico_subset_Icc_self ht)).2.2.2 y
      (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hc₁r))
    rw [← ENNReal.ofReal_mul hc₁.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcy (hv0' t ht y))
  exact h3.trans (h2.trans h1)

end Claim

end Bamler.MetricFlow

end
