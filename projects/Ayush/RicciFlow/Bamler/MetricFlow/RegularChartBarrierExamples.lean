/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartBarrier
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicExamples
import RicciFlow.Bamler.Transport.LocalCutoffDomain
import RicciFlow.Geometry.Flow.RicciFlow.LocalHeatCutoffLocal
import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling

/-!
# Checks of the chart heat barrier and of Claim 9.19.1

Companion of `RicciFlow.Bamler.MetricFlow.RegularChartBarrier` (blueprint bp919, CP2 stage 1).

## Consistency of the K-Prop with its template

`chartHeatBarrierExists_of_compactSpace`: restricted to the scope of its closed-manifold template
(`RicciFlow.Bamler.Transport.exists_local_heat_cutoff_on_ordinaryNeighborhood`: compact connected
manifolds, slabs of duration exactly `r²`), the statement of `ChartHeatBarrierExists` without its
chart-Lipschitz clause is a theorem, proved by the template itself with the template's constants
`c₀ = localHeatCutoffNormalizedOuterRadius (α / 2) K` and
`c₁ = localHeatCutoffNormalizedCoreRadius n (α / 2) K`. The extra numeric clause `c₀ < α / 2`
of the K-Prop holds for these constants
(`RicciFlow.Geometry.LocalBarrier.localHeatCutoffNormalizedOuterRadius_half_lt`); the relative
compactness hypothesis of the K-Prop is automatic on a compact manifold. So the K-Prop differs
from the checked template exactly by the localization (gap G1), the short slabs (finding F1) and
the chart-Lipschitz clause (S-PAIR L3). The template does not state that clause, and its cutoff
is only given existentially, so the clause is not checked here; it holds for the explicit
localized barrier `localHeatBarrier` (IC-44,
`RicciFlow.Geometry.LocalBarrier.locallyLipschitzOn_chart_localHeatBarrier_of_ball`). The K-Prop
itself, with the clause, is a theorem, `chartHeatBarrierExists` (`RegularChartBarrierDischarge`),
with the same constants.

## A consumer of the intermediate reduction

`RegularChart.exists_initial_mass_pos_of_pairing`: at the centre `q = p`, a conjugate heat flow
charging the chart ball `B_{g_t}(p, c₁ρ)` at some `t ∈ [t₁, t₂)` charges `B_{g_{t₁}}(p, c₀ρ)` at
the initial time, with the two explicit inputs of
`RegularChart.exists_mul_measure_image_ball_le_initial_of_pairing` (the K-Prop and the pairing
hypothesis for chart-Lipschitz subsolutions). Both inputs are now proved
(`chartHeatBarrierExists`; the integration lead's
`RegularChart.antitoneOn_integral_mul_of_locallyLipschitz`, IC-47). Consumers of the final,
unconditional form `RegularChart.exists_mul_measure_image_ball_le_initial` are in
`RicciFlow.Bamler.MetricFlow.RegularChartBarrierPairingExamples`.

## The shrinking round sphere

`sphereChart_exists_scale_curvDerivNorm_le` discharges the geometric hypotheses of Claim 9.19.1
on the identity chart `sphereChart` of the shrinking round sphere; an `example` applies the
intermediate reduction there.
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

section Template

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- **Consistency of the K-Prop with its template.** Restricted to compact connected manifolds and
slabs of duration exactly `r²`, the statement of `ChartHeatBarrierExists` without its
chart-Lipschitz clause holds, with the template's constants: it is
`RicciFlow.Bamler.Transport.exists_local_heat_cutoff_on_ordinaryNeighborhood` (Bamler I
Lemma 9.13, correction C9limited). The relative compactness hypothesis is dropped, being
automatic. The chart-Lipschitz clause (S-PAIR L3) is not stated by the template; it is proved for
the localized barrier in `chartHeatBarrierExists`. -/
theorem chartHeatBarrierExists_of_compactSpace :
    ∀ n : ℕ, n ≠ 0 → ∀ α K : ℝ, 0 < α → 0 ≤ K →
    ∃ c₀ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ c₀ ∧ c₀ < 1 ∧ c₀ < α / 2 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
        {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 n) (M := M) D), IsSolutionOn S →
        ∀ {a b r : ℝ}, 0 < r → b - a = r ^ 2 →
          Icc a b ⊆ D.carrier → Ioo a b ⊆ D.regular →
          MetricFamilyLocallySmoothOn S.base.metric a b → ∀ O : M,
          (∀ s ∈ Icc a b, ∀ y : M,
            riemannianEDistOf (S.base.metric b) O y < ENNReal.ofReal (α * r) →
              Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤
                K / r ^ 2) →
          ∃ u : ℝ → M → ℝ,
            IsBarrierHeatSubsolutionOn S.base.metric u a b ∧
            ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ) ∧
            (∀ s ∈ Icc a b, ∀ y, u s y ∈ Icc 0 1) ∧
            IsViscosityHeatSubsolutionOn S.base.metric u a b ∧
            ∀ s ∈ Icc a b,
              IsCompact (tsupport (u s)) ∧
              tsupport (u s) ⊆
                {y | riemannianEDistOf (S.base.metric s) O y < ENNReal.ofReal (c₀ * r)} ∧
              {y | riemannianEDistOf (S.base.metric s) O y < ENNReal.ofReal (c₀ * r)} ⊆
                {y | riemannianEDistOf (S.base.metric b) O y < ENNReal.ofReal (α / 2 * r)} ∧
              ∀ y, riemannianEDistOf (S.base.metric s) O y < ENNReal.ofReal (c₁ * r) →
                c₁ ≤ u s y := by
  intro n hn α K hα hK
  obtain ⟨hc₁, hcle, hc₀⟩ := RicciFlow.Bamler.Transport.localCutoffDomain_radii n hα hK
  refine ⟨_, _, hc₁, hcle, hc₀,
    RicciFlow.Geometry.LocalBarrier.localHeatCutoffNormalizedOuterRadius_half_lt hα hK,
    fun M _ _ _ _ _ _ D S hS a b r hr hab hslab hreg hg O hRic => ?_⟩
  obtain rfl : a = b - r ^ 2 := by linarith
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
  obtain ⟨-, -, -, u, -, -, hbar, hu, hbounds, hvisc, -, -, hprops⟩ :=
    RicciFlow.Bamler.Transport.exists_local_heat_cutoff_on_ordinaryNeighborhood S hS hr hα
      hslab hreg hg O hRic
  rw [finrank_euclideanSpace_fin] at hprops
  exact ⟨u, hbar, hu, hbounds, hvisc, hprops⟩

end Template

section Consumer

/-- **A consumer of the intermediate reduction of Claim 9.19.1**
(`RegularChart.exists_mul_measure_image_ball_le_initial_of_pairing`, with its two explicit
inputs: `ChartHeatBarrierExists`, proved as `chartHeatBarrierExists`, and the pairing
hypothesis for chart-Lipschitz subsolutions, proved as
`RegularChart.antitoneOn_integral_mul_of_locallyLipschitz`). At the centre `q = p`:
if a conjugate heat flow `μ` over `[t₁, t₂)` charges the chart ball `B_{g_t}(p, c₁ρ)` at some
`t ∈ [t₁, t₂)`, then it charges the chart ball `B_{g_{t₁}}(p, c₀ρ)` at the initial time. -/
theorem RegularChart.exists_initial_mass_pos_of_pairing (hK : ChartHeatBarrierExists.{u})
    (n : ℕ) (hn : n ≠ 0) (A : ℝ) :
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
        ∀ (hJ : Ico t₁ t₂ ⊆ I) (μ : (F.restrict hJ).ConjugateHeatFlow) (t : ℝ)
          (ht : t ∈ Ico t₁ t₂),
          0 < (μ.probability ⟨t, ht⟩).toMeasure
              (φ.slice ⟨t, φ.ordConnected_times.out h₁ h₂ (Ico_subset_Icc_self ht)⟩ ''
                {y | riemannianEDistOf (φ.metric t) p y < ENNReal.ofReal (c₁ * ρ)}) →
            0 < (μ.probability ⟨t₁, left_mem_Ico.2 (ht.1.trans_lt ht.2)⟩).toMeasure
              (φ.slice ⟨t₁, h₁⟩ ''
                {y | riemannianEDistOf (φ.metric t₁) p y < ENNReal.ofReal (c₀ * ρ)}) := by
  obtain ⟨c₀, c₁, hc₁, hc₁₀, hc₀, hclaim⟩ :=
    RegularChart.exists_mul_measure_image_ball_le_initial_of_pairing hK n hn A
  refine ⟨c₀, c₁, hc₁, hc₁₀, hc₀, ?_⟩
  intro I F φ hdim hpair p t₁ t₂ ρ h₁ h₂ h₁₂ hρ hT hcpt hcurv hJ μ t ht hpos
  have hpp : riemannianEDistOf (φ.metric t₂) p p < ENNReal.ofReal (ρ / 2) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (half_pos hρ)
  have h := (hclaim F φ hdim hpair p h₁ h₂ h₁₂ hρ hT hcpt hcurv hJ μ p hpp).2 t ht
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc₁).ne' hpos.ne') h

end Consumer

section Sphere

open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere

/-- The soliton metric `g₀ = 2 g_round` of `S²`. -/
local notation "g₀" => Bamler.SmoothFlow.ShrinkingRoundSphere.metric

/-- The shrinking-sphere flow at `s < 0` is the rescaled soliton metric `|s| g₀`. -/
private theorem flow_eq_scaleMetric {s : ℝ} (hs : s < 0) :
    flow s = scaleMetric (-s) (neg_pos.2 hs) g₀ :=
  SmoothRiemannianMetric.ext_inner fun x v w => by rw [flow_inner hs, scaleMetric_inner]

/-- The curvature norm along the shrinking sphere: `|Rm|_{g_s} = |Rm|_{g₀} / |s|`. -/
private theorem curvDerivNorm_flow {s : ℝ} (hs : s < 0) (y : S2) :
    CheegerGromovCompactness.curvDerivNorm 0 (flow s) y =
      CheegerGromovCompactness.curvDerivNorm 0 g₀ y / -s := by
  rw [flow_eq_scaleMetric hs, CheegerGromovCompactness.curvDerivNorm_scaleMetric, pow_zero,
    mul_one]

/-- The curvature norm of the soliton metric `g₀` of `S²` is bounded, `S²` being compact. -/
private theorem exists_curvDerivNorm_metric_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : S2, CheegerGromovCompactness.curvDerivNorm 0 g₀ x ≤ B := by
  have hc : Continuous fun x : S2 => CheegerGromovCompactness.curvDerivNorm 0 g₀ x :=
    (continuous_curvatureDerivativeNorm g₀ 0).congr
      (curvatureDerivativeNorm_eq_curvDerivNorm g₀ 0)
  obtain ⟨B, hB⟩ := (isCompact_univ.image hc).bddAbove
  exact ⟨max B 0, le_max_right _ _,
    fun x => (hB ⟨x, mem_univ x, rfl⟩).trans (le_max_left _ _)⟩

/-- **Non-vacuity of the geometric hypotheses of Claim 9.19.1** on an actual regular chart: the
identity chart `sphereChart` (`evolvingRegularChart`) of the shrinking round sphere. For
`t₁ ≤ t₂ < 0` there is a scale `ρ > 0` such that, at every centre `p`, the chart ball
`B_{g_{t₂}}(p, ρ)` is relatively compact and `|Rm| ≤ ρ⁻²` on `P(p; ρ, -(t₂ - t₁))`. -/
theorem sphereChart_exists_scale_curvDerivNorm_le {t₁ t₂ : ℝ} (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ < 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : sphereChart.Carrier,
      IsCompact (closure
        {y | riemannianEDistOf (sphereChart.metric t₂) p y < ENNReal.ofReal ρ}) ∧
      ∀ z ∈ StdParabolic.parabolicNbhd sphereChart.metric p t₂ ρ (-(t₂ - t₁)),
        CheegerGromovCompactness.curvDerivNorm 0 (sphereChart.metric z.1) z.2 ≤ (ρ ^ 2)⁻¹ := by
  obtain ⟨B, hB0, hB⟩ := exists_curvDerivNorm_metric_le
  have hT : 0 < -t₂ := neg_pos.2 h₂
  have : CompactSpace sphereChart.Carrier := inferInstanceAs (CompactSpace S2)
  refine ⟨Real.sqrt (-t₂ / (B + 1)), Real.sqrt_pos.2 (by positivity), fun p =>
    ⟨isClosed_closure.isCompact, fun z hz => ?_⟩⟩
  obtain ⟨s, y⟩ := z
  have hs : s ∈ Icc t₁ t₂ := by
    have h := hz.1
    rwa [show t₂ + -(t₂ - t₁) = t₁ by ring, uIcc_of_ge h₁₂] at h
  have hs0 : 0 < -s := neg_pos.2 (hs.2.trans_lt h₂)
  have hbound : ∀ x : S2,
      CheegerGromovCompactness.curvDerivNorm 0 (flow s) x ≤ (B + 1) / -t₂ := by
    intro x
    rw [curvDerivNorm_flow (neg_pos.1 hs0)]
    have h1 : CheegerGromovCompactness.curvDerivNorm 0 g₀ x ≤ B + 1 := (hB x).trans (by linarith)
    calc CheegerGromovCompactness.curvDerivNorm 0 g₀ x / -s ≤ (B + 1) / -s :=
          div_le_div_of_nonneg_right h1 hs0.le
      _ ≤ (B + 1) / -t₂ := div_le_div_of_nonneg_left (by linarith) hT (by linarith [hs.2])
  have hρ2 : (Real.sqrt (-t₂ / (B + 1)) ^ 2)⁻¹ = (B + 1) / -t₂ := by
    rw [Real.sq_sqrt (by positivity), inv_div]
  rw [hρ2]
  exact hbound y

/-- **The intermediate reduction of Claim 9.19.1 on the shrinking round sphere**: with its two
explicit inputs (the K-Prop and the pairing hypothesis for `sphereChart`, for chart-Lipschitz
subsolutions), the reduction applies to every conjugate heat flow over `[t₁, t₂)`,
`t₁ < t₂ < 0`, at every centre, at the scale of `sphereChart_exists_scale_curvDerivNorm_le`;
every geometric hypothesis is discharged. The final, unconditional form on `sphereChart` is in
`RicciFlow.Bamler.MetricFlow.RegularChartBarrierPairingExamples`. -/
example (hK : ChartHeatBarrierExists.{0})
    (hpair : ∀ a b : ℝ, a < b → Icc a b ⊆ sphereChart.times →
      ∀ u w : ℝ → sphereChart.Carrier → ℝ,
        IsBarrierHeatSubsolutionOn sphereChart.metric u a b →
        ContinuousOn (fun z : ℝ × sphereChart.Carrier => u z.1 z.2) (Icc a b ×ˢ univ) →
        (∀ s ∈ Icc a b, ∀ y, u s y ∈ Icc 0 1) →
        IsViscosityHeatSubsolutionOn sphereChart.metric u a b →
        (∀ α : sphereChart.Carrier,
          LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt (𝓡 sphereChart.dim) α).target)
            (fun z : ℝ × EuclideanSpace ℝ (Fin sphereChart.dim) =>
              u z.1 ((extChartAt (𝓡 sphereChart.dim) α).symm z.2))) →
        (∃ C : Set sphereChart.Carrier, IsCompact C ∧ ∀ s ∈ Icc a b, tsupport (u s) ⊆ C) →
        IsConjugateHeatOn sphereChart.metric a b w → (∀ s ∈ Icc a b, ∀ y, 0 ≤ w s y) →
        AntitoneOn (fun s => ∫ y, u s y * w s y
          ∂riemannianVolumeMeasure (𝓡 sphereChart.dim) sphereChart.Carrier
            (sphereChart.metric s)) (Icc a b))
    {t₁ t₂ : ℝ} (h₁₂ : t₁ < t₂) (h₂ : t₂ < 0) (hJ : Ico t₁ t₂ ⊆ Iio 0)
    (μ : (sphereFlow.restrict hJ).ConjugateHeatFlow) :
    ∃ c₀ c₁ ρ : ℝ, 0 < c₁ ∧ c₁ ≤ c₀ ∧ c₀ < 1 / 10 ∧ 0 < ρ ∧
      ∀ (p : sphereChart.Carrier) (t : ℝ) (ht : t ∈ Ico t₁ t₂),
        ENNReal.ofReal c₁ * (μ.probability ⟨t, ht⟩).toMeasure
            (sphereChart.slice ⟨t, (ht.2.trans h₂ : t < 0)⟩ ''
              {y | riemannianEDistOf (sphereChart.metric t) p y < ENNReal.ofReal (c₁ * ρ)}) ≤
          (μ.probability ⟨t₁, left_mem_Ico.2 h₁₂⟩).toMeasure
            (sphereChart.slice ⟨t₁, (h₁₂.trans h₂ : t₁ < 0)⟩ ''
              {y | riemannianEDistOf (sphereChart.metric t₁) p y < ENNReal.ofReal (c₀ * ρ)}) := by
  obtain ⟨ρ, hρ, hgeom⟩ := sphereChart_exists_scale_curvDerivNorm_le h₁₂.le h₂
  obtain ⟨c₀, c₁, hc₁, hc₁₀, hc₀, hclaim⟩ :=
    RegularChart.exists_mul_measure_image_ball_le_initial_of_pairing hK 2 two_ne_zero
      ((t₂ - t₁) / ρ ^ 2)
  refine ⟨c₀, c₁, ρ, hc₁, hc₁₀, hc₀, hρ, fun p t ht => ?_⟩
  have hT : t₂ - t₁ ≤ (t₂ - t₁) / ρ ^ 2 * ρ ^ 2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hρ.ne')]
  have hpp : riemannianEDistOf (sphereChart.metric t₂) p p < ENNReal.ofReal (ρ / 2) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (half_pos hρ)
  exact (hclaim sphereFlow sphereChart rfl hpair p (h₁₂.trans h₂ : t₁ < 0) h₂ h₁₂.le hρ hT
    (hgeom p).1 (hgeom p).2 hJ μ p hpp).2 t ht

end Sphere

end Bamler.MetricFlow

end
