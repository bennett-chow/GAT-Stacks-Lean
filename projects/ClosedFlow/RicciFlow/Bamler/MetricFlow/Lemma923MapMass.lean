/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapStageDensityHyp
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationShrink
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceDensityPositivity
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceZeroDimMassPos
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofConsumers

/-!
# The mass input of Claim 9.23.3 for the chart realization of Lemma 9.23

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`, l.5465–5473),
Claim 9.23.2 (`Cl_inf_vp_positive`, l.5540–5592) and the first step of the proof of Claim 9.23.3
(`Cl_construct_chi_infty_t`, l.5597–5625): the displayed liminf of l.5609–5611,
`liminf_i μ^i_t(B(φ_{i,t}(y), r')) = ∫_{B_{g'_t}(y, r')} v' dg'_t > 0`, which is the mass input
of Claim 9.23.3 (`Lemma923Map.Realization.MassPos`).

This file (checkpoint CP-M-c) proves `MassPos` for the chart realization of Lemma 9.23 after a
shrinking and a restriction, with no hypothesis beyond the setting of Section 9.4: the chart
densities (CP-M-b) discharge the density positivity headline
`Realization.exists_density_limit_pos_nhds` (IC-72, Claim 9.23.2 near `(t(x_∞), x_∞)`), whose
limit `v` is positive on `[a, b] × closure O`; on the window
`(max lo (t(x_∞) + a), min hi (t(x_∞) + b))` and the neighbourhood `O ∩ M'`, the conjugate heat
measures of the slice balls are bounded below along the subsequence of `v`.

## Main results

- `Realization.exists_eventually_le_measure_ball_slice_of_density_pos`: at a window time `w` and a
  point `p` near which the density limit `v(w - t(x_∞), ·)` is positive, the balls
  `B(φ_{φ n, w}(p), ρ)` eventually carry conjugate heat measure at least some `m > 0`.
- `Realization.exists_shrink_restrict_massPos` (CP-M.4): from the outputs of IC-72's headline, the
  realization shrunk to the window above and to `O ∩ M'`, restricted along `φ`, has `MassPos`.
- `Realization.massPos_shrink_restrict` (CP-M.4, explicit form; L7-W UC-D): the same with the
  shrunk realization named, window `(max lo (t(x_∞) + a), min hi (t(x_∞) + b))` and `M'' = O ∩ M'`
  (`Realization.time_mem_Ioo_max_min`: the window contains `t(x_∞)`); CP-M.4 is its corollary.
- `Lemma923Map.exists_chartRealization_massPos_of_chartFlows` (CP-M.5, chart form): chart data of
  nonzero dimension have a chart realization (`IsChartRealization`) with `MassPos`.
- `Witness.exists_chartRealization_massPos` (the export for L6 and L7): in the setting of
  Section 9.4, for a witness of smooth convergence at `x_∞` with `t(x_∞) < sup I^∞`, there are
  chart data, with their bounds `hb` and chart windows `hwk`, and a chart realization of them with
  `MassPos`, in every dimension (`n = 0` by `Realization.massPos_of_dim_eq_zero`).
- `Witness.exists_pointed_chartRealization_massPos` (L7-0): the same with the chart-point
  equations `ψ k (yk k, t(x_{φ₀ k})) = x_{φ₀ k}` as a further conjunct after `hb`, `hwk`.

## Proof of the mass step

Fix `w`, `p ∈ O ∩ M'` and `ρ > 0`, let `σ = w - t(x_∞) ∈ (a, b)` and `g₀ = L.limit σ`. The stages
`σ_n = w - t(x_{idx (φ n)})` tend to `σ`. Choose a compact `g₀`-ball `K ⊆ O` about `p` of radius
less than `ρ/4`, and `c > 0` the minimum of `v(σ, ·)` on `K`. Uniformly as `(σ', n) → (σ, ∞)`
(`LocalFlowLimitMovingStage`): pulled-back distances from `p` are at most twice those of `g₀`
(`exists_eventually_riemannianEDistOf_comparison`), `g₀ ≤ 2 φ_n^* g` on `K`, and the pulled-back
densities exceed `c/2` on `K`. At the stage `σ_n`, the slice map is `1`-Lipschitz
(`Realization.edist_slice_le`), so it maps `K` into the slice ball of radius `ρ`; by `hemb`, `hν`
and the volume comparison (`volumeMeasure_restrict_le`),
`μ(B(φ_{φ n,w}(p), ρ)) ≥ ∫_K u dvol ≥ (c/2) vol_{φ_n^* g}(K) ≥ (c/2) 2^{-d/2} vol_{g₀}(K) > 0`.
Only the inequality of the paper's display is used, and only the easy inclusion (images of
pulled-back balls lie in slice balls).

## Status

- `MassPos` is strictly stronger than the paper's `α` input (`liminf vⁱ(xᵢ) ≥ α`, R-AIR7 F2). It
  holds for the shrunk and restricted realization exported here, not for the realization of the
  constructor `exists_chartRealization_of_chartFlows` (which is not shown to satisfy it).
- The chart form and the `Witness` form are **P**: unconditional given the setting (IC-72's
  headline is a theorem, and the chart window is `Witness.exists_chartFlows_window_unconditional`).
- Claims 9.23.3–9.23.5 (CP-2 to CP-4) keep their own statements with `MassPos` as a hypothesis
  (**C on `MassPos`**); for the realization exported here that hypothesis is discharged by
  `Witness.exists_chartRealization_massPos`, but their labels are not changed by this file.
-/

open Set Filter MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-! ### The mass step for a general realization -/

namespace Lemma923Map.Realization

section Mass

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **The slice balls carry mass where the density limit is positive** (the displayed liminf in
the proof of Claim 9.23.3, inequality form). Let the slice maps be measurable embeddings (`hemb`)
pulling the conjugate heat measures back to the densities `u` (`hν`), and let `v` be a continuous
limit, uniform on compacts, of the pulled-back densities along `φ` (IC-45's output). At a window
time `w`, if `v(w - t(x_∞), ·)` is positive on an open neighbourhood `O` of `p`, then for every
`ρ > 0` the balls `B(φ_{φ n, w}(p), ρ)` eventually carry conjugate heat measure at least some
`m > 0`. -/
theorem exists_eventually_le_measure_ball_slice_of_density_pos
    (D : Realization P C J H L τ xInf xs) (u : ∀ i, ℝ → M i → ℝ)
    (hemb : ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw))
    (hν : ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback k (w - τ (L.sub k)))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun u k (w - τ (L.sub k), q.val)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) {O : Set L.domain} (hO : IsOpen O) {p : L.domain}
    (hpO : p ∈ O) (hpos : ∀ q ∈ O, 0 < v (w - xInf.time, q.val)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℝ≥0∞, 0 < m ∧ ∀ᶠ n in atTop,
      m ≤ ((P (some (D.idx (φ n)))).conjugate.probability ⟨w, D.times_some (φ n) hw⟩ :
        Measure _) (ball (D.slice (φ n) hw p) ρ) := by
  have : BorelSpace L.domain := borelSpace_borelOf L.domain
  -- the stages `σ_n = w - t(x_{idx (φ n)})` tend to `σ = w - t(x_∞)`, an interior time
  have hstage : Tendsto (fun n => (w - τ (L.sub (φ n)), n)) atTop
      (𝓝 (w - (xInf.time : ℝ)) ×ˢ atTop) :=
    (tendsto_const_nhds.sub (D.tendsto_base_time.comp hφ.tendsto_atTop)).prodMk tendsto_id
  have hσ := D.sub_time_mem_Ioo hw
  generalize w - (xInf.time : ℝ) = σ at hσ hpos hstage
  have : (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.limit σ)).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure _
  -- distances of the pulled-back metrics from `p`, uniformly as `(σ', k) → (σ, ∞)`
  obtain ⟨R₁, hR₁, -, hup⟩ := exists_eventually_riemannianEDistOf_comparison (L.limit σ)
    (fun z : ℝ × ℕ => L.pullback z.2 z.1)
    (fun K' hK' ε hε => L.eventually_quadratic_bounds_pullback hσ hK' hε)
    (isCompact_singleton (x := p))
  -- a compact `g₀`-ball `K ⊆ O` about `p` of radius `< min (R₁/2) (ρ/4)`
  have hr' : 0 < min (R₁ / 2) (ρ / 4) := lt_min (half_pos hR₁) (by linarith)
  obtain ⟨r₁, hr₁, hKc, hKO⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds (L.limit σ) p
      (inter_mem (hO.mem_nhds hpO)
        (setOf_riemannianEDistOf_lt_mem_nhds (L.limit σ) p (ENNReal.ofReal_pos.2 hr')))
  have hKn : riemannianClosedBallOf (L.limit σ) p r₁ ∈ 𝓝 p :=
    mem_of_superset (setOf_riemannianEDistOf_lt_mem_nhds (L.limit σ) p (ENNReal.ofReal_pos.2 hr₁))
      fun q (hq : riemannianEDistOf (L.limit σ) p q < ENNReal.ofReal r₁) => hq.le
  generalize riemannianClosedBallOf (L.limit σ) p r₁ = K at hKc hKO hKn
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hK0 : 0 < riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.limit σ) K :=
    Measure.measure_pos_of_mem_nhds _ hKn
  -- the minimum `c > 0` of `v(σ, ·)` on `K`
  have hvK : ContinuousOn (fun x : L.domain => v (σ, x.val)) K :=
    hvc.comp (continuous_const.prodMk continuous_subtype_val).continuousOn fun x _ => ⟨hσ, x.2⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn ⟨p, mem_of_mem_nhds hKn⟩ hvK
  have hc : 0 < v (σ, x₀.val) := hpos x₀ (hKO hx₀).1
  -- the three uniform events as `(σ', n) → (σ, ∞)`, read at the indices `φ n`
  have hφ' : Tendsto (fun z : ℝ × ℕ => (z.1, φ z.2)) (𝓝 σ ×ˢ atTop) (𝓝 σ ×ˢ atTop) :=
    tendsto_fst.prodMk (hφ.tendsto_atTop.comp tendsto_snd)
  have hev : ∀ᶠ z : ℝ × ℕ in 𝓝 σ ×ˢ atTop,
      (∀ q : L.domain, riemannianEDistOf (L.limit σ) p q < ENNReal.ofReal R₁ →
        riemannianEDistOf (L.pullback (φ z.2) z.1) p q ≤ 2 * riemannianEDistOf (L.limit σ) p q) ∧
      (∀ x ∈ K, ∀ X : TangentSpace 𝓘(ℝ, E) x,
        (1 - 1 / 2) * (L.limit σ).inner x X X ≤ (L.pullback (φ z.2) z.1).inner x X X) ∧
      ∀ x ∈ K, dist (L.pullbackFun u (φ z.2) (z.1, x.val)) (v (σ, x.val)) < v (σ, x₀.val) / 2 := by
    filter_upwards [hφ'.eventually hup,
      hφ'.eventually (L.eventually_quadratic_bounds_pullback hσ hKc (one_half_pos (α := ℝ))),
      L.eventually_dist_pullbackFun_lt u hvc hvu hσ hKc (half_pos hc)] with z h₁ h₂ h₃
    exact ⟨h₁ p (mem_singleton p), fun x hx X => (h₂ x hx X).1, h₃⟩
  -- the mass `m = (c/2) 2^{-d/2} vol_{g₀}(K)`
  set S : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2 ^ Module.finrank ℝ E))
  refine ⟨ENNReal.ofReal (v (σ, x₀.val) / 2) *
      (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.limit σ) K / S),
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 (half_pos hc)).ne'
      (ENNReal.div_pos_iff.2 ⟨hK0.ne', ENNReal.ofReal_ne_top⟩).ne',
    (hstage.eventually hev).mono fun n hn => ?_⟩
  obtain ⟨hdist, hquad, hdens⟩ := hn
  -- the slice map sends `K` into the slice ball of radius `ρ`
  have hKA : D.slice (φ n) hw '' K ⊆ ball (D.slice (φ n) hw p) ρ := by
    rintro _ ⟨q, hq, rfl⟩
    have hq₀ : riemannianEDistOf (L.limit σ) p q < ENNReal.ofReal (min (R₁ / 2) (ρ / 4)) :=
      (hKO hq).2
    have hq₁ : riemannianEDistOf (L.limit σ) p q < ENNReal.ofReal R₁ :=
      hq₀.trans_le (ENNReal.ofReal_le_ofReal (by linarith [min_le_left (R₁ / 2) (ρ / 4)]))
    refine mem_ball'.2 (edist_lt_ofReal.1 ?_)
    calc edist (D.slice (φ n) hw p) (D.slice (φ n) hw q)
        ≤ riemannianEDistOf (L.pullback (φ n) (w - τ (L.sub (φ n)))) p q :=
          D.edist_slice_le (φ n) hw p q
      _ ≤ 2 * riemannianEDistOf (L.limit σ) p q := hdist q hq₁
      _ ≤ 2 * ENNReal.ofReal (min (R₁ / 2) (ρ / 4)) := by gcongr
      _ = ENNReal.ofReal (2 * min (R₁ / 2) (ρ / 4)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ < ENNReal.ofReal ρ :=
          (ENNReal.ofReal_lt_ofReal_iff hρ).2 (by linarith [min_le_right (R₁ / 2) (ρ / 4)])
  -- the volume of `K` for `g₀` against that for the pulled-back metric
  have hvol : riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.limit σ) K ≤
      S * riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback (φ n) (w - τ (L.sub (φ n)))) K := by
    have h := Measure.le_iff'.1 (volumeMeasure_restrict_le
      (L.pullback (φ n) (w - τ (L.sub (φ n)))) (L.limit σ) two_pos hKm
      fun x hx X => by linarith [hquad x hx X]) univ
    rwa [Measure.restrict_apply_univ, Measure.smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul] at h
  -- the pulled-back densities exceed `c/2` on `K`
  have hdK : ∀ x ∈ K, ENNReal.ofReal (v (σ, x₀.val) / 2) ≤
      ENNReal.ofReal (L.pullbackFun u (φ n) (w - τ (L.sub (φ n)), x.val)) := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ := hdens x hx
    rw [Real.dist_eq, abs_lt] at h₁
    have h₂ : v (σ, x₀.val) ≤ v (σ, x.val) := isMinOn_iff.1 hmin x hx
    linarith [h₁.1]
  calc ENNReal.ofReal (v (σ, x₀.val) / 2) *
        (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.limit σ) K / S)
      ≤ ENNReal.ofReal (v (σ, x₀.val) / 2) *
        riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback (φ n) (w - τ (L.sub (φ n)))) K := by
        gcongr
        exact ENNReal.div_le_of_le_mul' hvol
    _ = ∫⁻ _ in K, ENNReal.ofReal (v (σ, x₀.val) / 2)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback (φ n) (w - τ (L.sub (φ n)))) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ q in K, ENNReal.ofReal (L.pullbackFun u (φ n) (w - τ (L.sub (φ n)), q.val))
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback (φ n) (w - τ (L.sub (φ n)))) :=
        setLIntegral_mono' hKm hdK
    _ = ((riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
          (L.pullback (φ n) (w - τ (L.sub (φ n))))).withDensity
        fun q => ENNReal.ofReal (L.pullbackFun u (φ n) (w - τ (L.sub (φ n)), q.val))) K :=
        (withDensity_apply _ hKm).symm
    _ = ((P (some (D.idx (φ n)))).conjugate.probability ⟨w, D.times_some (φ n) hw⟩ :
          Measure _) (D.slice (φ n) hw '' K) := by
        rw [← hν (φ n) w hw, (hemb (φ n) w hw).comap_apply]
    _ ≤ ((P (some (D.idx (φ n)))).conjugate.probability ⟨w, D.times_some (φ n) hw⟩ :
          Measure _) (ball (D.slice (φ n) hw p) ρ) := measure_mono hKA

/-- **The window of the explicit shrink contains `t(x_∞)`**: for `a < 0 < b`,
`t(x_∞) ∈ (max lo (t(x_∞) + a), min hi (t(x_∞) + b))` (the window of
`Realization.massPos_shrink_restrict`). -/
theorem time_mem_Ioo_max_min (D : Realization P C J H L τ xInf xs) {a b : ℝ} (ha : a < 0)
    (hb : 0 < b) :
    (xInf.time : ℝ) ∈ Ioo (max D.lo (xInf.time + a)) (min D.hi (xInf.time + b)) :=
  ⟨max_lt D.time_mem.1 (by linarith), lt_min D.time_mem.2 (by linarith)⟩

/-- **The mass step with the shrink made explicit** (CP-M.4, explicit form; L7-W UC-D). Under the
hypotheses of `exists_shrink_restrict_massPos`, the realization shrunk to the window
`(max lo (t(x_∞) + a), min hi (t(x_∞) + b))` and the neighbourhood `O ∩ M'`, and restricted along
`φ`, satisfies `MassPos`. Unlike `exists_shrink_restrict_massPos`, the window and the
neighbourhood of the resulting realization are explicit (`shrink_lo`, `shrink_hi`,
`shrink_space`), so that its shape can be controlled (the uniform chart clause). -/
theorem massPos_shrink_restrict (D : Realization P C J H L τ xInf xs)
    (u : ∀ i, ℝ → M i → ℝ)
    (hemb : ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw))
    (hν : ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback k (w - τ (L.sub k)))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun u k (w - τ (L.sub k), q.val)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {O : Set L.domain} (hO : IsOpen O)
    (hcO : (⟨L.center, L.center_mem⟩ : L.domain) ∈ O)
    (hpos : ∀ σ ∈ Icc a b, ∀ q ∈ closure O, 0 < v (σ, q.val)) :
    ((D.shrink (max D.lo (xInf.time + a)) (min D.hi (xInf.time + b)) (le_max_left _ _)
      (min_le_left _ _) (D.time_mem_Ioo_max_min ha hb) (O ∩ D.space) (hO.inter D.isOpen_space)
      inter_subset_right ⟨hcO, D.center_mem_space⟩).restrict φ hφ).MassPos := by
  intro w hw p hp ρ hρ
  have hw' : w ∈ Ioo D.lo D.hi :=
    Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _) hw
  have hσ : w - (xInf.time : ℝ) ∈ Icc a b :=
    ⟨by linarith [(le_max_right D.lo (xInf.time + a)).trans_lt hw.1],
      by linarith [hw.2.trans_le (min_le_right D.hi (xInf.time + b))]⟩
  exact D.exists_eventually_le_measure_ball_slice_of_density_pos u hemb hν hφ hvc hvu hw' hO hp.1
    (fun q hq => hpos _ hσ q (subset_closure hq)) hρ

/-- **The mass step** (CP-M.4; Claim 9.23.2 and the displayed liminf of Claim 9.23.3). Let the
slice maps of `D` be measurable embeddings (`hemb`) pulling the conjugate heat measures back to the
densities `u` (`hν`), and let `v`, `φ`, `a < 0 < b` and `O` be as in the output of the density
positivity headline `Realization.exists_density_limit_pos_nhds` (IC-72): `v` is a continuous
limit, uniform on compacts, of the pulled-back densities along `φ`, positive on
`[a, b] × closure O` with `O` an open neighbourhood of the centre. Then the realization shrunk to
the window `(max lo (t(x_∞) + a), min hi (t(x_∞) + b))` and the neighbourhood `O ∩ M'`, and
restricted along `φ`, satisfies `MassPos`. -/
theorem exists_shrink_restrict_massPos (D : Realization P C J H L τ xInf xs)
    (u : ∀ i, ℝ → M i → ℝ)
    (hemb : ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw))
    (hν : ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback k (w - τ (L.sub k)))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun u k (w - τ (L.sub k), q.val)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {O : Set L.domain} (hO : IsOpen O)
    (hcO : (⟨L.center, L.center_mem⟩ : L.domain) ∈ O)
    (hpos : ∀ σ ∈ Icc a b, ∀ q ∈ closure O, 0 < v (σ, q.val)) :
    ∃ (lo' hi' : ℝ) (hlo : D.lo ≤ lo') (hhi : hi' ≤ D.hi) (hT : (xInf.time : ℝ) ∈ Ioo lo' hi')
      (space' : Set L.domain) (hopen : IsOpen space') (hsub : space' ⊆ D.space)
      (hc : (⟨L.center, L.center_mem⟩ : L.domain) ∈ space'),
      ((D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).restrict φ hφ).MassPos :=
  ⟨_, _, le_max_left _ _, min_le_left _ _, D.time_mem_Ioo_max_min ha hb, O ∩ D.space,
    hO.inter D.isOpen_space, inter_subset_right, ⟨hcO, D.center_mem_space⟩,
    D.massPos_shrink_restrict u hemb hν hφ hvc hvu ha hb hO hcO hpos⟩

end Mass

end Lemma923Map.Realization

/-! ### The chart realization with its mass input -/

namespace Lemma923Map

section Chart

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **The chart realization of Lemma 9.23 with the mass input** (CP-M.5, chart form; status P).
In the setting of Section 9.4, let points `x_i ∈ X^i` converge to `x_∞` within `𝔉` with
`t(x_∞) < sup I^∞`, and let `ψ_k` be regular charts of `X^{φ₀ k}` of dimension `n ≠ 0` through
`x_{φ₀ k}` whose chart flows satisfy the bounds of Definition 9.20 and whose time intervals are
neighbourhoods of `[t(x_{φ₀ k}) - r², t(x_{φ₀ k}) + r²]`. Then the chart flows have a local flow
limit `L` with a realization `D` which is the chart realization of the chart data and satisfies
`MassPos`. Here `D` is the realization of `exists_chartRealization_of_chartFlows`, shrunk and
restricted along the subsequence of the density limit (`Realization.exists_shrink_restrict_massPos`,
fed by IC-72's `Realization.exists_density_limit_pos_nhds` for the chart densities). -/
theorem exists_chartRealization_massPos_of_chartFlows (hS : Setting P C J H)
    {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) {n : ℕ} [NeZero n] {r α : ℝ} (hr : 0 < r)
    (hα : 0 < α) {φ₀ : ℕ → ℕ} (hφ₀ : StrictMono φ₀)
    (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
    (yk : ∀ k, (ψ k).Carrier) (ht : ∀ k, ((xs (φ₀ k)).time : ℝ) ∈ (ψ k).times)
    (happ : ∀ k, (ψ k).toSpaceTime (yk k, ⟨_, ht k⟩) = xs (φ₀ k))
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds r α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - r ^ 2) ((xs (φ₀ k)).time + r ^ 2) ⊆
      (ψ k).openTimes) :
    ∃ L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
        hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2),
      ∃ D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs,
        (∀ k, (D.chart k).dim = n) ∧ D.IsChartRealization ψ hn yk ∧ D.MassPos := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
  obtain ⟨L, D, hdim, hD⟩ := exists_chartRealization_of_chartFlows hS hconv hlt hr hα hφ₀ ψ hn
    yk ht happ hb hwk
  obtain ⟨hsol, hslab, hreg, hu, hPDE, hu0, hmass⟩ :=
    chartFlowDensity_spec hr ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) hb hwk
  obtain ⟨φ, v, hφ, hvs, hvu, -, a, b, ha, hb', -, O, hO, hcO, -, hpos⟩ :=
    D.exists_density_limit_pos_nhds (fun k => hsol (L.sub k)) hslab hreg _ zero_le_one
      (fun k => hu (L.sub k)) (fun k => hPDE (L.sub k)) (fun k => hu0 (L.sub k))
      (fun k σ hσ => (setLIntegral_le_lintegral _ _).trans (hmass (L.sub k) σ hσ))
      hD.measurableEmbedding_slice (hD.comap_slice_eq_withDensity hwk)
  obtain ⟨lo', hi', hlo, hhi, hT, sp, hsp, hsub, hc, hmp⟩ :=
    D.exists_shrink_restrict_massPos _ hD.measurableEmbedding_slice
      (hD.comap_slice_eq_withDensity hwk) hφ hvs.continuousOn hvu ha hb' hO hcO hpos
  exact ⟨L.restrict φ hφ, (D.shrink lo' hi' hlo hhi hT sp hsp hsub hc).restrict φ hφ,
    fun k => hdim (φ k), (hD.shrink hlo hhi hT hsp hsub hc).restrict hφ, hmp⟩

end Chart

end Lemma923Map

/-! ### The realization with its mass input from a witness -/

section Witness

variable {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **The chart realization of Lemma 9.23 with the mass input and the chart points, from a
witness** (status P; L7-0, the export for L7): `Witness.exists_chartRealization_massPos` with the
chart-point equations of the chart data as a further conjunct (after `hb`, `hwk`): `t(x_{φ₀ k})` is
a time of `ψ k` and `ψ k (yk k, t(x_{φ₀ k})) = x_{φ₀ k}`. With `ChartFlowLimit.toChart_center`
this is the centre equation of the realization (its field `base`). -/
theorem Witness.exists_pointed_chartRealization_massPos (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r α : ℝ) (hr : 0 < r), 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧
      ∃ (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
        (yk : ∀ k, (ψ k).Carrier),
        (∀ k, (((ψ k).toChartFlow (yk k) (w.point (φ₀ k)).time).castDim (hn k)).Bounds r α) ∧
        (∀ k, Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
          (ψ k).openTimes) ∧
        (∀ k, ∃ ht : ((w.point (φ₀ k)).time : ℝ) ∈ (ψ k).times,
          (ψ k).toSpaceTime (yk k, ⟨_, ht⟩) = w.point (φ₀ k)) ∧
        ∃ (L : ChartFlowLimit
            (fun k => ((ψ k).toChartFlow (yk k) (w.point (φ₀ k)).time).castDim (hn k))
            hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
          (D : Lemma923Map.Realization P C J H L (fun k => ((w.point (φ₀ k)).time : ℝ)) xInf
            w.point),
          D.IsChartRealization ψ hn yk ∧ D.MassPos := by
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, hk⟩ := w.exists_chartFlows_window_unconditional hS hlt
  choose ψ hn yk ht happ hb hwk using hk
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · obtain ⟨L, D, hdim, hC⟩ := Lemma923Map.exists_chartRealization_of_chartFlows hS w.converges
      hlt hr hα hφ₀ ψ hn yk ht happ hb hwk
    exact ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, fun k => ⟨ht k, happ k⟩, L, D, hC,
      D.massPos_of_dim_eq_zero fun k => (hdim k).trans h0⟩
  · have : NeZero n := ⟨hpos.ne'⟩
    obtain ⟨L, D, -, hC, hmp⟩ := Lemma923Map.exists_chartRealization_massPos_of_chartFlows hS
      w.converges hlt hr hα hφ₀ ψ hn yk ht happ hb hwk
    exact ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, fun k => ⟨ht k, happ k⟩, L, D, hC, hmp⟩

/-- **The chart realization of Lemma 9.23 with the mass input, from a witness** (status P; the
export for L6 and L7). In the setting of Section 9.4, let the convergence be smooth at `x_∞`
(witness `w`) with `t(x_∞) < sup I^∞`. Then there are a dimension `n`, `r, α > 0`, a subsequence
`φ₀`, regular charts `ψ k` of `X^{φ₀ k}` of dimension `n` with chart points `yk k`, whose chart
flows satisfy the bounds of Definition 9.20 at `(r, α)` (the first conjunct, `hb`) and whose time
intervals are neighbourhoods of `[t(x_{φ₀ k}) - r², t(x_{φ₀ k}) + r²]` (the second, `hwk`), a local
flow limit `L` of the chart flows and a realization `D` of `L` which is the chart realization of
the chart data and satisfies `MassPos`. No hypothesis beyond the setting is needed: the chart data
are `Witness.exists_chartFlows_window_unconditional`; for `n = 0` the realization of
`exists_chartRealization_of_chartFlows` has `MassPos` (`Realization.massPos_of_dim_eq_zero`), and
for `n ≠ 0` the chart form `Lemma923Map.exists_chartRealization_massPos_of_chartFlows` applies. -/
theorem Witness.exists_chartRealization_massPos (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r α : ℝ) (hr : 0 < r), 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧
      ∃ (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
        (yk : ∀ k, (ψ k).Carrier),
        (∀ k, (((ψ k).toChartFlow (yk k) (w.point (φ₀ k)).time).castDim (hn k)).Bounds r α) ∧
        (∀ k, Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
          (ψ k).openTimes) ∧
        ∃ (L : ChartFlowLimit
            (fun k => ((ψ k).toChartFlow (yk k) (w.point (φ₀ k)).time).castDim (hn k))
            hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
          (D : Lemma923Map.Realization P C J H L (fun k => ((w.point (φ₀ k)).time : ℝ)) xInf
            w.point),
          D.IsChartRealization ψ hn yk ∧ D.MassPos := by
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, -, L, D, hC, hmp⟩ :=
    w.exists_pointed_chartRealization_massPos hS hlt
  exact ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩

end Witness

end Bamler.MetricFlow.SmoothConvergence

end
