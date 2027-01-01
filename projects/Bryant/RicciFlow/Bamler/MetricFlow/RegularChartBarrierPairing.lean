/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartBarrierDischarge
import RicciFlow.Bamler.MetricFlow.LipschitzPairingRegularChart

/-!
# Claim 9.19.1, unconditional

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Lemma 9.19 (`Lem_HK_regular_weak`), Claim 9.19.1 (TeX l.5208–5228); blueprint bp919, checkpoint
CP2, stage 3.

`RegularChart.exists_mul_measure_image_ball_le_initial_of_pairing` (CP2a) proves Claim 9.19.1
from two inputs: the chart heat barrier `ChartHeatBarrierExists`, proved in CP2b
(`chartHeatBarrierExists`), and a pairing monotonicity on the chart for chart-Lipschitz barrier
subsolutions. The second input is the integration lead's theorem
`RegularChart.antitoneOn_integral_mul_of_locallyLipschitz` (IC-47,
`RicciFlow.Bamler.MetricFlow.LipschitzPairingRegularChart`), whose premises are those of the
pairing hypothesis verbatim; the chart-Lipschitz premise is met by the barrier of the K-Prop
(the explicit `localHeatBarrier`, IC-44, S-PAIR L3). So Claim 9.19.1 has **no** remaining
unproved premise.

## Results

* `RegularChart.exists_mul_measure_image_ball_le_initial`: **Claim 9.19.1**, unconditional. Its
  docstring records why the chart balls of the statement are the length-metric balls of `R_t`
  of the paper.

Consumers (the Claim applied to the backward kernel flow, with both conclusions used, on an
abstract chart and on the shrinking round sphere) are in
`RicciFlow.Bamler.MetricFlow.RegularChartBarrierPairingExamples`.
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

/-- **Claim 9.19.1** (Bamler, Inventiones 2023, proof of Lemma 9.19, TeX l.5208–5228, with the
corrections F1 (any duration `≤ A ρ²`) and F2 (constants depend on `n`)).
Claim 9.19.1, unconditional: the barrier is proved (CP2b) and the pairing is the integration
lead's `RegularChart.antitoneOn_integral_mul_of_locallyLipschitz` (IC-47), fed by the
chart-Lipschitz barrier (IC-44).

For `n ≥ 1` and `A` there are `0 < c₁ ≤ c₀ < 1/10`, depending only on `(n, A)`, with the
following property. Let `φ` be a regular chart of dimension `n`, `t₁ ≤ t₂` times of its
interval, `0 < ρ`, `t₂ - t₁ ≤ A ρ²`, the closure of `B_{g_{t₂}}(p, ρ)` compact and `|Rm| ≤ ρ⁻²`
on `P(p; ρ, -(t₂ - t₁))`. Let `μ` be a conjugate heat flow over `[t₁, t₂)` and
`q ∈ B_{g_{t₂}}(p, ρ/2)`. Then `B_{g_s}(q, c₀ρ) ⊆ B_{g_{t₂}}(q, ρ/10)` for `s ∈ [t₁, t₂]`, and
`c₁ μ_t(φ_t(B_{g_t}(q, c₁ρ))) ≤ μ_{t₁}(φ_{t₁}(B_{g_{t₁}}(q, c₀ρ)))` for `t ∈ [t₁, t₂)`.

Proof: `RegularChart.exists_mul_measure_image_ball_le_initial_of_pairing` with the proved
barrier `chartHeatBarrierExists`; its pairing input is
`RegularChart.antitoneOn_integral_mul_of_locallyLipschitz`.

**Remark (chart balls are `R_s`-balls; not formalized here).** The statement uses chart balls
`B_{g'_s}(q, cρ)` where the paper uses the balls `B_{g_s}(x'(s), cρ)` of the length metric of
`R_s`, with `x'(s) = φ_s(q)`. Under the compact-closure hypothesis they agree for `c ≤ c₀` and
`s ∈ [t₁, t₂]`: `φ_s(B_{g'_s}(q, cρ)) = B_{g_s}(φ_s(q), cρ)`.
* `⊆`: `φ_s` pulls `g_s` back to `g'_s`, so chart paths and their images have equal lengths.
* `⊇`: by the first conclusion, `B_{g'_s}(q, c₀ρ) ⊆ B_{g'_{t₂}}(q, ρ/10) ⊆ B_{g'_{t₂}}(p, ρ)`,
  whose closure `K` is compact. A path in `R_s` from `φ_s(q)` of `g_s`-length `< cρ` lifts
  through `φ_s` while it stays in the open set `φ_s(M')`. The lift has the same length, so it
  stays in `B_{g'_s}(q, cρ) ⊆ K`. As `φ_s(K)` is closed, the path cannot leave `φ_s(M')`: it
  is the image of a chart path of `g'_s`-length `< cρ`.

Downstream, the time-local comparison is `RegularChart.ChartBallsAgreeAt`, with its bridges
`RegularChart.ChartBallsAgreeAt.regularSliceEDist_eq_edist` and
`RegularChart.ChartBallsAgreeAt.regularSliceEDist_lt_iff`. -/
theorem RegularChart.exists_mul_measure_image_ball_le_initial (n : ℕ) (hn : n ≠ 0) (A : ℝ) :
    ∃ c₀ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ c₀ ∧ c₀ < 1 / 10 ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (φ : F.RegularChart), φ.dim = n →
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
  obtain ⟨c₀, c₁, hc₁, hc₁₀, hc₀, hclaim⟩ :=
    RegularChart.exists_mul_measure_image_ball_le_initial_of_pairing chartHeatBarrierExists n hn A
  exact ⟨c₀, c₁, hc₁, hc₁₀, hc₀, fun F φ hdim =>
    hclaim F φ hdim (RegularChart.antitoneOn_integral_mul_of_locallyLipschitz φ)⟩

end Bamler.MetricFlow

end
