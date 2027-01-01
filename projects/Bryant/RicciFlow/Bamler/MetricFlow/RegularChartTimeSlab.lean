/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChart
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimates
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonPacking
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.EndpointRiemannNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge
import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import DifferentialGeometry.Geometry.Curvature.RiemannPerturbation
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-!
# The hypotheses of Proposition 9.16(a) on a time slab of a regular chart

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Proposition
9.16(a) (`Prop_HK_regular`, arXiv v2 `synthflow31-arxiv-2.tex` l.5141–5147), in the chart form
`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated`
(`RegularPartKernelSpeedBDimFree`): at a chart point `p` and times `t₁ ≤ t₂` of the chart, with
`t₂ - t₁ ≤ A r²`, it asks for the closure of the chart ball `B_{g_{t₂}}(p, r)` to be compact and for
`|Rm| ≤ r⁻²` on the chart parabolic neighbourhood `[t₁, t₂] × B_{g_{t₂}}(p, r)`.

This file supplies these hypotheses with **one radius `r` for all `t₂` of a slab `[a, b]`**, at a
point of a regular chart and at the image point in a second chart under an injective local
diffeomorphism whose pulled-back metrics are `C²`-close to the first chart's. This is the
"chart-level unscathed and curvature glue" that scout S-L9 planned for Theorem 9.21(d)
(`Thm_smooth_convergence_d`, l.5444; proof l.6165–6186) in atlas lane A4 (the lead's assignment,
the related development): the stages of an atlas member get the hypotheses of Proposition 9.16(a)
from field (a) of the member alone.

## Main results (all label P)

- `RegularChart.exists_curvDerivNorm_le_of_isCompact`: `|Rm|` is bounded on `[a, b] × K` for a
  compact `K` (joint continuity of `|Rm|` along a smooth Ricci flow, up to the closed ends).
- `RegularChart.kernelSpeed_hyps_of_curvDerivNorm_le`: given a compact closed ball
  `B̄_{g_b}(p, R)` with `|Rm| ≤ C₀` over `[a, b]`, the hypotheses of Proposition 9.16(a) hold at
  `(p, t₂)` back to `a`, for every `t₂ ∈ [a, b]`, at every radius `r` with `r √Λ ≤ R` and
  `C₀ ≤ r⁻²` (`Λ = slabDistortion`).
- `RegularChart.kernelSpeed_hyps_of_pullback`: the same at `(f q, t₂)` in a second chart `ψ`, for
  an injective local diffeomorphism `f` whose pull-backs of the metrics of `ψ` are `δ`-close in
  `C²` to those of `φ` on the ball over `[a, b]`, and `q` within `R/2` of `p`, at every radius `r`
  with `4 r √(2Λ) ≤ R` and `stageCurvConst ≤ r⁻²`.

The numeric definitions `slabDistortion` (the metric distortion `exp(2 n² C₀ (b - a))` of a slab)
and `stageCurvConst` (the constant of the curvature perturbation estimate) are data, not `Prop`s.

## Proofs

- The bound on `|Rm|`: closed-slab smoothness (`IsRicciFlowOn.locallySmooth`,
  `MetricFamilyLocallySmoothOn.contMDiffOn`) makes the chart Gram matrix jointly smooth, hence the
  curvature norm jointly continuous (`covariantRiemannNormSq_contMDiffOn`).
- The limit-chart point: the balls of the times of the slab lie in one ball
  (`ChartCutoff.riemannianBallOf_subset_of_curvDerivNorm_le`, metric distortion along a Ricci flow
  with bounded curvature).
- The image point: `g_b ≤ Λ g_{t₂}` (`ChartCutoff.metric_inner_le_of_curvDerivNorm_le`) and
  `g_{t₂} ≤ 2 f^* h_{t₂}` (from `C⁰`-closeness) give the lower bound of DifferentialGeometry's ball
  capture through `f` restricted to the open set `⊤` (`ball_subset_image_of_metric_lower_on_opens`):
  the ball `B_{h_{t₂}}(f q, r)` lies in the compact image of a closed ball. Curvature is natural
  under the local diffeomorphism (`curvDerivNorm_localPullMetric`) and moves little under
  `C²`-small perturbation (`sqrt_normSq_metricRm04At_le_of_metricDerivNorm_le`).
-/

open Set
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal

noncomputable section

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- **`|Rm|` is bounded on compact slabs of a regular chart** (label P). For chart times `a < b`
and a compact `K` of the chart manifold, `|Rm_{g'_s}|` is bounded on `[a, b] × K`: the chart flow
is smooth up to the closed ends of `[a, b]`, so the curvature norm is jointly continuous there. -/
theorem RegularChart.exists_curvDerivNorm_le_of_isCompact {F : MetricFlow.{u} I}
    (φ : F.RegularChart) {a b : ℝ} (ha : a ∈ φ.times) (hb : b ∈ φ.times) (hab : a < b)
    {K : Set φ.Carrier} (hK : IsCompact K) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ s ∈ Icc a b, ∀ y ∈ K, curvDerivNorm 0 (φ.metric s) y ≤ C₀ := by
  have hg := (φ.isRicciFlowOn.locallySmooth a ha b hb hab.le).contMDiffOn
  have hgram := fun x₀ i j =>
    DifferentialGeometry.Geometry.Curvature.chartGramMatrix_joint_contMDiffOn
      (fun s => φ.metric s) (Icc a b) hg x₀ i j
  have hc := DifferentialGeometry.PDE.RicciFlow.covariantRiemannNormSq_contMDiffOn φ.metric
    (Icc a b) (uniqueDiffOn_Icc hab) hgram 0
  have hcont : ContinuousOn (fun z : ℝ × φ.Carrier => curvDerivNorm 0 (φ.metric z.1) z.2)
      (Icc a b ×ˢ univ) := by
    have h := hc.continuousOn.sqrt
    simpa only [curvDerivNorm, curvDerivNormSq, curvCovDeriv_normSq_eq] using h
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hcont.mono (prod_mono subset_rfl (subset_univ K)))
  exact ⟨max B 0, le_max_right _ _, fun s hs y hy =>
    (le_abs_self _).trans ((hB (s, y) ⟨hs, hy⟩).trans (le_max_left _ _))⟩

/-- **The metric distortion of a chart slab** (a numeric definition): `exp(2 n² C₀ (b - a))`, the
factor by which the metrics at two times of `[a, b]` of an `n`-dimensional Ricci flow with
`|Rm| ≤ C₀` can differ (`RicciFlow.Geometry.ChartCutoff.metric_inner_le_of_curvDerivNorm_le`). -/
def slabDistortion (n : ℕ) (C₀ a b : ℝ) : ℝ :=
  Real.exp (2 * ((n : ℝ) ^ 2 * C₀) * (b - a))

/-- The metric distortion of a slab is at least `1` (label P). -/
theorem one_le_slabDistortion {n : ℕ} {C₀ a b : ℝ} (hC₀ : 0 ≤ C₀) (hab : a ≤ b) :
    1 ≤ slabDistortion n C₀ a b :=
  Real.one_le_exp (by have := sub_nonneg.2 hab; positivity)

/-- **The hypotheses of Proposition 9.16(a) at a chart point, uniformly in the later time**
(label P). Let `B̄_{g_b}(p, R)` be compact with `|Rm| ≤ C₀` on it over the chart slab `[a, b]`,
and `r √Λ ≤ R`, `C₀ ≤ r⁻²` with `Λ = slabDistortion`. Then for every `t₂ ∈ [a, b]` the chart ball
`B_{g_{t₂}}(p, r)` has compact closure and `|Rm| ≤ r⁻²` on `[a, t₂] × B_{g_{t₂}}(p, r)`. The balls
of the slab lie in `B_{g_b}(p, R)` (metric distortion along the Ricci flow). -/
theorem RegularChart.kernelSpeed_hyps_of_curvDerivNorm_le {F : MetricFlow.{u} I}
    (φ : F.RegularChart) {a b : ℝ} (ha : a ∈ φ.times) (hb : b ∈ φ.times) (hab : a < b)
    {p : φ.Carrier} {R C₀ r : ℝ}
    (hcpt : IsCompact (riemannianClosedBallOf (φ.metric b) p R))
    (hcurv : ∀ s ∈ Icc a b, ∀ y ∈ riemannianClosedBallOf (φ.metric b) p R,
      curvDerivNorm 0 (φ.metric s) y ≤ C₀)
    (hrR : r * Real.sqrt (slabDistortion φ.dim C₀ a b) ≤ R)
    (hrC : C₀ ≤ (r ^ 2)⁻¹) {t₂ : ℝ} (ht₂ : t₂ ∈ Icc a b) :
    IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) ∧
      ∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-(t₂ - a)),
        curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹ := by
  have hsub : Icc a b ⊆ φ.times := φ.ordConnected_times.out ha hb
  have hpK : p ∈ riemannianClosedBallOf (φ.metric b) p R := by
    change riemannianEDistOf _ p p ≤ _
    rw [riemannianEDistOf_self]; exact zero_le
  have hbc : ∀ {s' : ℝ} {R' : ℝ} {y : φ.Carrier}, y ∈ riemannianBallOf (φ.metric s') p R' →
      y ∈ riemannianClosedBallOf (φ.metric s') p R' := fun hy =>
    le_of_lt (show riemannianEDistOf (I := 𝓡 φ.dim) _ p _ < _ from hy)
  have hC₀ : 0 ≤ C₀ := (Real.sqrt_nonneg _).trans (hcurv b (right_mem_Icc.2 hab.le) p hpK)
  have hΛ : 0 < Real.sqrt (slabDistortion φ.dim C₀ a b) :=
    Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (one_le_slabDistortion hC₀ hab.le))
  have hball : riemannianBallOf (φ.metric t₂) p r ⊆ riemannianBallOf (φ.metric b) p R := by
    have h := RicciFlow.Geometry.ChartCutoff.riemannianBallOf_subset_of_curvDerivNorm_le
      φ.metric φ.isRicciFlowOn hab hsub (right_mem_Icc.2 hab.le) ht₂ p (R := R) (K := C₀)
      (fun y hy σ hσ => hcurv σ hσ y (hbc hy))
    rw [finrank_euclideanSpace_fin] at h
    refine (riemannianBallOf_mono _ _ ?_).trans h
    change r ≤ R / Real.sqrt (slabDistortion φ.dim C₀ a b)
    rw [le_div_iff₀ hΛ]
    exact hrR
  refine ⟨?_, ?_⟩
  · have hcl : closure (riemannianBallOf (φ.metric t₂) p r) ⊆
        riemannianClosedBallOf (φ.metric b) p R :=
      closure_minimal (hball.trans fun y hy => hbc hy)
        (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
    exact hcpt.of_isClosed_subset isClosed_closure hcl
  · rintro ⟨s, y⟩ ⟨hs, hy⟩
    rw [show t₂ + -(t₂ - a) = a by ring, uIcc_of_ge ht₂.1] at hs
    exact (hcurv s ⟨hs.1, hs.2.trans ht₂.2⟩ y (hbc (hball hy))).trans hrC

/-- **The constant of the curvature perturbation estimate** (a numeric definition):
`4 (C₀ + n² δ (C₀ + 360))`, a bound for `|Rm_h|` where `|Rm_g| ≤ C₀` and `h` is `δ`-close to `g` in
`C²` (`DifferentialGeometry.Geometry.Curvature.sqrt_normSq_metricRm04At_le_of_metricDerivNorm_le`).
-/
def stageCurvConst (n : ℕ) (C₀ δ : ℝ) : ℝ :=
  4 * (C₀ + (n : ℝ) ^ 2 * δ * (C₀ + 360))

/-- **The hypotheses of Proposition 9.16(a) at an image point, from `C²`-closeness of pulled-back
metrics** (label P). Let `f` be an injective local diffeomorphism from the manifold of a regular
chart `φ` to that of a regular chart `ψ` (of any flow), `B̄_{g_b}(p, R)` compact with `|Rm| ≤ C₀`
on it over the chart slab `[a, b]` of `φ`, the pull-backs `f^* h_s` of the metrics of `ψ`
`δ`-close to `g_s` in `C²` on that ball for `s ∈ [a, b]` (with `n δ ≤ 1/2` and `δ ≤ 1/2`), and
`q` within `R/2` of `p` for `g_b`. If `4 r √(2Λ) ≤ R` and `stageCurvConst ≤ r⁻²`, then for every
`t₂ ∈ [a, b]` the ball `B_{h_{t₂}}(f q, r)` of `ψ` has compact closure and `|Rm_{h_s}| ≤ r⁻²` on
`[a, t₂] × B_{h_{t₂}}(f q, r)`. -/
theorem RegularChart.kernelSpeed_hyps_of_pullback {I' : Set ℝ} {F : MetricFlow.{u} I}
    {F' : MetricFlow.{u} I'} (φ : F.RegularChart) (ψ : F'.RegularChart)
    (f : φ.Carrier → ψ.Carrier) (hf : IsLocalDiffeomorph (𝓡 φ.dim) (𝓡 ψ.dim) ∞ f)
    (hinj : Function.Injective f) {a b : ℝ} (ha : a ∈ φ.times) (hb : b ∈ φ.times) (hab : a < b)
    {p q : φ.Carrier} {R C₀ δ r : ℝ} (hR : 0 < R)
    (hcpt : IsCompact (riemannianClosedBallOf (φ.metric b) p R))
    (hcurv : ∀ s ∈ Icc a b, ∀ y ∈ riemannianClosedBallOf (φ.metric b) p R,
      curvDerivNorm 0 (φ.metric s) y ≤ C₀)
    (hδ : 0 ≤ δ) (hδn : (φ.dim : ℝ) * δ ≤ 1 / 2) (hδ2 : δ ≤ 1 / 2)
    (hclose : ∀ s ∈ Icc a b, metricDerivNormSupOn (riemannianClosedBallOf (φ.metric b) p R) 2
      (localPullMetric (ψ.metric s) f hf) (φ.metric s) (φ.metric s) < δ)
    (hq : riemannianEDistOf (φ.metric b) p q < ENNReal.ofReal (R / 2))
    (hrR : 4 * r * Real.sqrt (2 * slabDistortion φ.dim C₀ a b) ≤ R)
    (hrC : stageCurvConst φ.dim C₀ δ ≤ (r ^ 2)⁻¹) {t₂ : ℝ} (ht₂ : t₂ ∈ Icc a b) :
    IsCompact (closure {y | riemannianEDistOf (ψ.metric t₂) (f q) y < ENNReal.ofReal r}) ∧
      ∀ z ∈ StdParabolic.parabolicNbhd ψ.metric (f q) t₂ r (-(t₂ - a)),
        curvDerivNorm 0 (ψ.metric z.1) z.2 ≤ (r ^ 2)⁻¹ := by
  classical
  have hsub : Icc a b ⊆ φ.times := φ.ordConnected_times.out ha hb
  have hpK : p ∈ riemannianClosedBallOf (φ.metric b) p R := by
    change riemannianEDistOf _ p p ≤ _
    rw [riemannianEDistOf_self]; exact zero_le
  have hC₀ : 0 ≤ C₀ := (Real.sqrt_nonneg _).trans (hcurv b (right_mem_Icc.2 hab.le) p hpK)
  set Λ := slabDistortion φ.dim C₀ a b with hΛdef
  have hΛ1 : 1 ≤ Λ := one_le_slabDistortion hC₀ hab.le
  -- the ball about `q` lies in the ball about `p`
  have hqK : riemannianClosedBallOf (φ.metric b) q (R / 2) ⊆
      riemannianClosedBallOf (φ.metric b) p R := by
    intro y hy
    change riemannianEDistOf _ p y ≤ _
    calc riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric b) p y
        ≤ riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric b) p q +
          riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric b) q y :=
          riemannianEDistOf_triangle _ _ _ _
      _ ≤ ENNReal.ofReal (R / 2) + ENNReal.ofReal (R / 2) := add_le_add hq.le hy
      _ = ENNReal.ofReal R := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hcptq : IsCompact (riemannianClosedBallOf (φ.metric b) q (R / 2)) :=
    hcpt.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) hqK
  -- (i) `g_b ≤ Λ g_{t₂}` on the ball
  have hcmp : ∀ y ∈ riemannianClosedBallOf (φ.metric b) p R, ∀ v : TangentSpace (𝓡 φ.dim) y,
      (φ.metric b).inner y v v ≤ Λ * (φ.metric t₂).inner y v v := by
    intro y hy v
    have h := RicciFlow.Geometry.ChartCutoff.metric_inner_le_of_curvDerivNorm_le φ.metric
      φ.isRicciFlowOn hab hsub (x := y) (K := C₀) (fun σ hσ => hcurv σ hσ y hy)
      (right_mem_Icc.2 hab.le) ht₂ v
    rwa [finrank_euclideanSpace_fin] at h
  -- (ii) `g_{t₂} ≤ 2 f^* h_{t₂}` on the ball
  have hpull : ∀ y ∈ riemannianClosedBallOf (φ.metric b) p R, ∀ v : TangentSpace (𝓡 φ.dim) y,
      (φ.metric t₂).inner y v v ≤ 2 * (ψ.metric t₂).inner (f y)
        (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) f y v) (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) f y v) := by
    intro y hy v
    have hd := (derivNorm_le_sup hcpt (Nat.zero_le 2) (localPullMetric (ψ.metric t₂) f hf)
      (φ.metric t₂) (φ.metric t₂) hy).trans_lt (hclose t₂ ht₂)
    have hb := metricQuadFormDiff_le_metricDerivNorm (localPullMetric (ψ.metric t₂) f hf)
      (φ.metric t₂) (φ.metric t₂) y v
    have hfin : Module.finrank ℝ (TangentSpace (𝓡 φ.dim) y) = φ.dim :=
      finrank_euclideanSpace_fin
    rw [hfin, localPullMetric_inner] at hb
    have hnn : 0 ≤ (φ.metric t₂).inner y v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact ((φ.metric t₂).pos y v hv).le
    have hm0 : 0 ≤ metricDerivNorm 0 (localPullMetric (ψ.metric t₂) f hf) (φ.metric t₂)
        (φ.metric t₂) y := Real.sqrt_nonneg _
    have hnm : (φ.dim : ℝ) * metricDerivNorm 0 (localPullMetric (ψ.metric t₂) f hf)
        (φ.metric t₂) (φ.metric t₂) y ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg _)).trans hδn
    have h3 := mul_le_mul_of_nonneg_right hnm hnn
    have h4 := (abs_le.1 hb).1
    nlinarith
  -- (iii) ball capture through `f`, restricted to the open set `⊤`
  let U : TopologicalSpace.Opens φ.Carrier := ⊤
  let f' : U → ψ.Carrier := fun x => f x
  have hf' : IsLocalDiffeomorph (𝓡 φ.dim) (𝓡 ψ.dim) ∞ f' :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open U (hf.isLocalDiffeomorphOn _)
  have hinj' : Function.Injective f' := fun x y hxy => Subtype.ext (hinj hxy)
  have hsq : 0 < Real.sqrt (2 * Λ) := Real.sqrt_pos.2 (by linarith)
  have hcap0 := DifferentialGeometry.Geometry.Metric.ball_subset_image_of_metric_lower_on_opens
    (ψ.metric t₂) (φ.metric b) U f' hf' hinj' ⟨q, trivial⟩ (half_pos hR) hsq hcptq
    (fun _ _ => trivial) (fun x hx v => by
      rw [Real.sq_sqrt (by linarith)]
      have h1 := hcmp x.val (hqK hx) v
      have h2 := mul_le_mul_of_nonneg_left (hpull x.val (hqK hx) v)
        (by linarith : (0 : ℝ) ≤ Λ)
      rw [show mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) f' x = mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) f x.val from
        DifferentialGeometry.mfderiv_restrict_open f U x]
      change (φ.metric b).inner x.val v v ≤ 2 * Λ * (ψ.metric t₂).inner (f x.val)
        (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) f x.val v) (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) f x.val v)
      linarith)
  have hcap : riemannianBallOf (ψ.metric t₂) (f q) (R / 2 / Real.sqrt (2 * Λ)) ⊆
      f '' riemannianClosedBallOf (φ.metric b) q (R / 2) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hcap0 hy
    exact ⟨x.val, hx, rfl⟩
  have hrR' : r ≤ R / 2 / Real.sqrt (2 * Λ) := by
    rw [le_div_iff₀ hsq]; linarith
  have hrball : riemannianBallOf (ψ.metric t₂) (f q) r ⊆
      f '' riemannianClosedBallOf (φ.metric b) q (R / 2) :=
    (riemannianBallOf_mono _ _ hrR').trans hcap
  have hcimg : IsCompact (f '' riemannianClosedBallOf (φ.metric b) q (R / 2)) :=
    hcptq.image hf.contMDiff.continuous
  refine ⟨hcimg.of_isClosed_subset isClosed_closure (closure_minimal hrball hcimg.isClosed), ?_⟩
  -- (iv) curvature through the pull-back
  rintro ⟨s, y⟩ ⟨hs, hy⟩
  rw [show t₂ + -(t₂ - a) = a by ring, uIcc_of_ge ht₂.1] at hs
  have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht₂.2⟩
  obtain ⟨y', hy', rfl⟩ := hrball hy
  have hy'K := hqK hy'
  change curvDerivNorm 0 (ψ.metric s) (f y') ≤ (r ^ 2)⁻¹
  rw [← curvDerivNorm_localPullMetric (ψ.metric s) f hf 0 y']
  have hjet : ∀ k : ℕ, k ≤ 2 → metricDerivNorm k (localPullMetric (ψ.metric s) f hf)
      (φ.metric s) (φ.metric s) y' ≤ δ := fun k hk =>
    (derivNorm_le_sup hcpt hk _ _ _ hy'K).trans (hclose s hs').le
  have hpert :=
    DifferentialGeometry.Geometry.Curvature.sqrt_normSq_metricRm04At_le_of_metricDerivNorm_le
      (φ.metric s) (localPullMetric (ψ.metric s) f hf) y' hδ2 hjet
  rw [finrank_euclideanSpace_fin] at hpert
  have hcy := hcurv s hs' y' hy'K
  change Real.sqrt (Tensor0SBundle.normSq0S (φ.metric s) y' 4
    (DifferentialGeometry.Geometry.Curvature.metricRm04 (φ.metric s) y')) ≤ C₀ at hcy
  rw [DifferentialGeometry.Geometry.Curvature.metricRm04_apply] at hcy
  change Real.sqrt (Tensor0SBundle.normSq0S (localPullMetric (ψ.metric s) f hf) y' 4
    (DifferentialGeometry.Geometry.Curvature.metricRm04
      (localPullMetric (ψ.metric s) f hf) y')) ≤ _
  rw [DifferentialGeometry.Geometry.Curvature.metricRm04_apply]
  refine hpert.trans (le_trans ?_ hrC)
  unfold stageCurvConst
  have hX := Real.sqrt_nonneg (Tensor0SBundle.normSq0S (φ.metric s) y' 4
    (DifferentialGeometry.Geometry.Curvature.metricRm04At (φ.metric s) y'))
  have hn2 : 0 ≤ (φ.dim : ℝ) ^ 2 * δ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hcy hn2]

end Bamler.MetricFlow
