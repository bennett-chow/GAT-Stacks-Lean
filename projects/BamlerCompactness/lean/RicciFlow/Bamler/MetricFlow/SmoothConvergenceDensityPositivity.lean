/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceMassLowerBound
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitMovingStage
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitPositivity
import RicciFlow.Analysis.Heat.SmoothKernelMeasure
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-!
# Positivity of the limit density at the base time of a Lemma 9.23 realization

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Lemma 9.23, Claim 9.23.2 (arXiv v2 `synthflow31-arxiv-2.tex`): the limit `v'` of the pulled-back
conjugate heat densities `φ_i^* v^i` is positive near `(t(x_∞), x_∞)`. The paper reads this off
`∫_{B(x_∞, r*/2)} v'_{t(x_∞)} ≥ ½ μ^∞_{t*}(B(x*, r*/4)) > 0` and the strong maximum principle.

This file proves it for a realization `D : Lemma923Map.Realization P C J H L τ xInf xs` of the
maps `φ_k` of the proof (checkpoint CP-1a), with times re-centred at `t(x_∞)` (stage `σ = 0`),
and with no lower bound `α` on the densities.

## Main results

- `Realization.ball_slice_subset_image`: at an intrinsic time `w`, the slice ball
  `B(φ_{k,w}(p), ρ)`, `ρ ≤ ρ₀`, lies in the image under `φ_{k,w}` of the ball of radius `ρ` of
  the pulled-back metric `φ_k^* g^{idx k}_w` (step S5's ball inclusion).
- `Realization.exists_pos_density_limit` (**S5**): given the stage identity of the chart
  densities (`hemb`, `hν`) and a locally uniform density limit `v` along `φ` (IC-45's output),
  `v(0, ·)` is positive somewhere in every open neighbourhood `O` of the centre.
- `Realization.exists_density_limit_pos_nhds` (**the headline**, CP-M's input): under IC-45's
  hypotheses and `hemb`, `hν`, IC-45's limit `v` is positive on a compact product
  `[a, b] × closure O` with `a < 0 < b` and `O` an open, relatively compact neighbourhood of the
  centre.

## Proof of S5

Suppose `v(0, ·) ≤ 0` on `O`. Fix a compact closed ball `K ⊆ O` of `g₀ = L.limit 0` about the
centre. As `(σ, k) → (0, ∞)` the pulled-back metrics `L.pullback k σ` converge to `g₀`
(module `LocalFlowLimitMovingStage`), so uniformly in such `(σ, k)`: their balls of a fixed radius
`ρ` about the centre lie in `K` (`exists_eventually_riemannianEDistOf_comparison`), their volumes
of `K` are at most `√(2ⁿ) vol_{g₀}(K)` (`volumeMeasure_restrict_le`), and the pulled-back densities
are `< ε` on `K` (`eventually_dist_pullbackFun_lt`, with `v(0, ·) ≤ 0` on `K`). The mass lower
bound S4 (`exists_eventually_le_measure_ball_slice_center`) gives `m > 0` and `δ > 0`; choose
`ε` with `ε √(2ⁿ) vol_{g₀}(K) < m`. At one good time `w < t(x_∞)` close to `t(x_∞)` and a large
index `k = φ n` (stage `w - τ(L.sub k)` close to `0`), the ball inclusion and `hν` give
`m ≤ μ^{idx k}_w(B(x_k(w), ρ)) ≤ ∫_K u_k(w - τ(L.sub k)) dvol ≤ ε √(2ⁿ) vol_{g₀}(K) < m`.

## The greatest time

The base time `σ₀ = 0` is an interior time of the window `((s + t)/2, t)` of `L`
(`Realization.sub_time_mem_Ioo` at `t(x_∞)`): this uses the strict bound `t(x_∞) < hi` of the
field `time_mem`. An open window above `t(x_∞)` exists only because `t(x_∞)` is not the greatest
time: the construction of the realization (`Lemma923Map.exists_realization_of_chartFlows`) takes
the hypothesis `hlt : ∃ s ∈ I^∞, t(x_∞) < s` (V-9 Claim 1) and records it in the field
`below_top`. IC-45's limit and IC-48's positivity live on the open window, so this is where the
exclusion of `t(x_∞) = t_max` enters (both in `exists_pos_density_limit` and in the headline).

## The hypotheses `hemb`, `hν`

They are plain hypotheses (the slice maps are measurable embeddings; the pulled-back conjugate heat
measures have the pulled-back densities `u` with respect to the pulled-back volume, at the moving
stages `w - τ(L.sub k)`), discharged by the consumer (CP-M); they package no conclusion.
-/

open Set Filter MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

namespace Lemma923Map

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

namespace Realization

/-- **Slice balls lie in the images of pulled-back balls** (the ball inclusion of step S5). At an
intrinsic time `w` of the window, for `p` in the closure of `M'` and `ρ ≤ ρ₀`, the ball
`B(φ_{k,w}(p), ρ)` of the slice `X^{idx k}_w` lies in the image under `φ_{k,w}` of the ball of
radius `ρ` about `p` of the pulled-back metric `φ_k^* g^{idx k}_w`: chart balls realise slice
balls at intrinsic times (`RegularChart.exists_slice_eq_riemannianEDistOf_eq_of_isIntrinsicAt`),
and chart balls of radius `ρ₀` lift isometrically into the limit domain (the field `room`). -/
theorem ball_slice_subset_image (D : Realization P C J H L τ xInf xs) (k : ℕ) {w : ℝ}
    (hw : w ∈ Ioo D.lo D.hi)
    (hint : (P (some (D.idx k))).flow.IsIntrinsicAt ⟨w, D.times_some k hw⟩) {p : L.domain}
    (hp : p ∈ closure D.space) {ρ : ℝ} (hρ : ρ ≤ D.ρ₀) :
    ball (D.slice k hw p) ρ ⊆ D.slice k hw ''
      {q | riemannianEDistOf (L.pullback k (w - τ (L.sub k))) p q < ENNReal.ofReal ρ} := by
  intro z hz
  have hz' : edist (D.slice k hw p) z < ENNReal.ofReal ρ := edist_lt_ofReal.2 (mem_ball'.1 hz)
  have hzρ₀ : edist (D.slice k hw p) z < ENNReal.ofReal D.ρ₀ :=
    hz'.trans_le (ENNReal.ofReal_le_ofReal hρ)
  have ht : w ∈ (D.chart k).times := (D.window_openTimes k (Ioo_subset_Icc_self hw)).1
  have hacc : MetricFlow.IsLeftAccumulationTime (P (some (D.idx k))).times w := by
    intro ε hε
    refine ⟨max (w - ε / 2) ((D.lo + w) / 2), D.times_some k ⟨?_, ?_⟩, ?_, ?_⟩
    · exact (show D.lo < (D.lo + w) / 2 by linarith [hw.1]).trans_le (le_max_right _ _)
    · exact (max_lt (by linarith) (by linarith [hw.1])).trans hw.2
    · exact (show w - ε < w - ε / 2 by linarith).trans_le (le_max_left _ _)
    · exact max_lt (by linarith) (by linarith [hw.1])
  obtain ⟨hcpt, hlift⟩ := D.room k w hw p hp
  obtain ⟨a, ha, hda⟩ := (D.chart k).exists_slice_eq_riemannianEDistOf_eq_of_isIntrinsicAt
    (t := ⟨w, D.times_some k hw⟩) ht hacc hint hcpt subset_closure hzρ₀
  obtain ⟨q, hq, hdq⟩ := hlift a (hda.trans_lt hzρ₀)
  refine ⟨q, ?_, ?_⟩
  · exact hdq.trans_lt (hda.trans_lt hz')
  · exact (congrArg ((D.chart k).slice ⟨w, ht⟩) hq).trans ha

section Density

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **S5: the limit density is positive at the base time near the centre** (Bamler, Claim 9.23.2,
`v'_{t(x_∞)} ≢ 0` near `x_∞`; route 5(b) of the scout S-L4BC, with no lower bound `α`). Let the
slice maps be measurable embeddings (`hemb`) and pull the conjugate heat measures back to the
densities `u` of the pulled-back volumes at the moving stages `w - τ(L.sub k)` (`hν`), and let `v`
be a continuous, locally uniform limit of the pulled-back densities along `φ` on
`((s + t)/2, t) × domain` (IC-45's output). Then in every open neighbourhood `O` of the centre
there is `q` with `v(0, q) > 0` (stage `0` is the time `t(x_∞)`). -/
theorem exists_pos_density_limit (D : Realization P C J H L τ xInf xs)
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
    (O : Set L.domain) (hO : IsOpen O) (hcO : (⟨L.center, L.center_mem⟩ : L.domain) ∈ O) :
    ∃ q ∈ O, 0 < v (0, q.val) := by
  by_contra hneg
  simp only [not_exists, not_and, not_lt] at hneg
  have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have : BorelSpace L.domain := borelSpace_borelOf L.domain
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.limit 0)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  set c : L.domain := ⟨L.center, L.center_mem⟩
  -- the base time `σ₀ = 0` is interior to the window of `L` (here `t(x_∞) < hi` enters)
  have h0 : (0 : ℝ) ∈ Ioo ((s + t) / 2) t := by
    have h := D.sub_time_mem_Ioo D.time_mem
    rwa [sub_self] at h
  -- a compact closed ball `K ⊆ O` of `g₀ = L.limit 0` about the centre
  obtain ⟨r₁, hr₁, hKc, hKO⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (L.limit 0) c (hO.mem_nhds hcO)
  have hKmem : ∀ q : L.domain, riemannianEDistOf (L.limit 0) c q ≤ ENNReal.ofReal r₁ →
      q ∈ riemannianClosedBallOf (L.limit 0) c r₁ := fun q hq => hq
  generalize riemannianClosedBallOf (L.limit 0) c r₁ = K at hKc hKO hKmem
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  -- distances of `L.pullback k σ` against those of `g₀`, uniformly as `(σ, k) → (0, ∞)`
  obtain ⟨R₁, hR₁, hlow, -⟩ := exists_eventually_riemannianEDistOf_comparison (L.limit 0)
    (fun p : ℝ × ℕ => L.pullback p.2 p.1)
    (fun K' hK' ε hε => L.eventually_quadratic_bounds_pullback h0 hK' hε)
    (isCompact_singleton (x := c))
  set ρ : ℝ := min D.ρ₀ (min (R₁ / 2) (r₁ / 2))
  have hρ : 0 < ρ := lt_min D.ρ₀_pos (lt_min (half_pos hR₁) (half_pos hr₁))
  have hρ₀ : ρ ≤ D.ρ₀ := min_le_left _ _
  have hρR : ρ ≤ R₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρr : ρ ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- S4: the mass lower bound `m` at the chart points of the centre
  obtain ⟨m, hm, δ₄, hδ₄, hS4⟩ := D.exists_eventually_le_measure_ball_slice_center hρ
  -- the volume budget `V` and a density level `ε` with `ε V < m`
  set V : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2 ^ Module.finrank ℝ E)) *
    riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.limit 0) K
  have hV : V ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKc.measure_lt_top.ne
  obtain ⟨ε, hε, hεV⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε * V < m := by
    have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * V) (𝓝[>] 0) (𝓝 0) := by
      have h := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ))))
        (Or.inr hV)
      rw [ENNReal.ofReal_zero, zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h₁, h₂⟩ := ((hlim.eventually (gt_mem_nhds hm)).and self_mem_nhdsWithin).exists
    exact ⟨ε, h₂, h₁⟩
  -- the three uniform events as `(σ, n) → (0, ∞)`, read at the indices `φ n`
  have hφ' : Tendsto (fun p : ℝ × ℕ => (p.1, φ p.2)) (𝓝 0 ×ˢ atTop) (𝓝 0 ×ˢ atTop) :=
    tendsto_fst.prodMk (hφ.tendsto_atTop.comp tendsto_snd)
  have hev : ∀ᶠ p : ℝ × ℕ in 𝓝 0 ×ˢ atTop,
      (∀ q : L.domain, riemannianEDistOf (L.pullback (φ p.2) p.1) c q <
          ENNReal.ofReal (1 / 2 * R₁) →
        ENNReal.ofReal (1 / 2) * riemannianEDistOf (L.limit 0) c q ≤
          riemannianEDistOf (L.pullback (φ p.2) p.1) c q) ∧
      (∀ x ∈ K, ∀ X : TangentSpace 𝓘(ℝ, E) x,
        (L.pullback (φ p.2) p.1).inner x X X ≤ 2 * (L.limit 0).inner x X X) ∧
      ∀ x ∈ K, dist (L.pullbackFun u (φ p.2) (p.1, x.val)) (v (0, x.val)) < ε := by
    filter_upwards [hφ'.eventually (hlow (1 / 2) (by norm_num) (by norm_num)),
      hφ'.eventually (L.eventually_quadratic_bounds_pullback h0 hKc one_pos),
      L.eventually_dist_pullbackFun_lt u hvc hvu h0 hKc hε] with p h₁ h₂ h₃
    refine ⟨fun q hq => h₁ c (mem_singleton c) q hq, fun x hx X => ?_, h₃⟩
    have h := (h₂ x hx X).2
    rwa [one_add_one_eq_two] at h
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 hev
  obtain ⟨δ₀, hδ₀, hδ₀pa⟩ := Metric.eventually_nhds_iff.1 hpa
  -- one good time `w ∈ (t(x_∞) - min δ₄ (δ₀/2), t(x_∞))`
  set T : ℝ := (xInf.time : ℝ)
  obtain ⟨Q, -, hQ, hdense⟩ := D.exists_countable_dense_isGoodTime
  have hlo := D.time_mem.1
  have hhi := D.time_mem.2
  have hmin : 0 < min δ₄ (δ₀ / 2) := lt_min hδ₄ (half_pos hδ₀)
  have ha₁ := le_max_left D.lo (T - min δ₄ (δ₀ / 2))
  have ha₂ := le_max_right D.lo (T - min δ₄ (δ₀ / 2))
  have haT : max D.lo (T - min δ₄ (δ₀ / 2)) < T := max_lt hlo (by linarith)
  obtain ⟨w, hwa, hwQ⟩ := mem_closure_iff.1
    (hdense (show (max D.lo (T - min δ₄ (δ₀ / 2)) + T) / 2 ∈ Ioo D.lo D.hi from
      ⟨by linarith, by linarith⟩)) (Ioo (max D.lo (T - min δ₄ (δ₀ / 2))) T) isOpen_Ioo
    ⟨by linarith, by linarith⟩
  have hg := hQ w hwQ
  have hw := hg.1
  have hwT : w < T := hwa.2
  have hTw₄ : T - w < δ₄ := by linarith [hwa.1, min_le_left δ₄ (δ₀ / 2)]
  have hTw₀ : T - w < δ₀ / 2 := by linarith [hwa.1, min_le_right δ₄ (δ₀ / 2)]
  -- a large index `k = φ n`: S4 holds and the stage `w - τ(L.sub k)` is within `δ₀` of `0`
  have hstage : ∀ᶠ n in atTop, dist (w - τ (L.sub (φ n))) 0 < δ₀ := by
    have h : Tendsto (fun n => w - τ (L.sub (φ n))) atTop (𝓝 (w - T)) :=
      tendsto_const_nhds.sub (D.tendsto_base_time.comp hφ.tendsto_atTop)
    filter_upwards [Metric.tendsto_nhds.1 h (δ₀ / 2) (half_pos hδ₀)] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hn.1, hn.2]
  obtain ⟨n, hn4, hn0, hnb⟩ :=
    ((hφ.tendsto_atTop.eventually (hS4 w hg hwT hTw₄)).and (hstage.and hpb)).exists
  obtain ⟨hlow', hquad, hdens⟩ := hpab (hδ₀pa hn0) hnb
  have hdens' : ∀ x ∈ K,
      dist (L.pullbackFun u (φ n) (w - τ (L.sub (φ n)), x.val)) (v (0, x.val)) < ε := hdens
  -- the pulled-back ball of radius `ρ` lies in `K`
  have hsub : {q | riemannianEDistOf (L.pullback (φ n) (w - τ (L.sub (φ n)))) c q <
      ENNReal.ofReal ρ} ⊆ K := by
    intro q (hq : riemannianEDistOf (L.pullback (φ n) (w - τ (L.sub (φ n)))) c q <
      ENNReal.ofReal ρ)
    apply hKmem
    have h₂ := hlow' q (hq.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
    calc riemannianEDistOf (L.limit 0) c q
        = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * riemannianEDistOf (L.limit 0) c q) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ρ := by
          gcongr
          exact h₂.trans hq.le
      _ = ENNReal.ofReal (2 * ρ) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ ENNReal.ofReal r₁ := ENNReal.ofReal_le_ofReal (by linarith)
  -- the volume of `K` for the pulled-back metric is at most `V`
  have hvolK : riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
      (L.pullback (φ n) (w - τ (L.sub (φ n)))) K ≤ V := by
    have h := Measure.le_iff'.1 (volumeMeasure_restrict_le (L.limit 0)
      (L.pullback (φ n) (w - τ (L.sub (φ n)))) two_pos hKm hquad) univ
    rwa [Measure.restrict_apply_univ, Measure.smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul] at h
  -- the chain `m ≤ μ(B(x_k(w), ρ)) ≤ ∫_K u dvol ≤ ε vol(K) ≤ ε V < m`
  have hle : m ≤ ENNReal.ofReal ε * V := by
    calc m ≤ ((P (some (D.idx (φ n)))).conjugate.probability ⟨w, D.times_some (φ n) hw⟩ :
          Measure _) (ball (D.slice (φ n) hw c) ρ) := hn4
      _ ≤ ((P (some (D.idx (φ n)))).conjugate.probability ⟨w, D.times_some (φ n) hw⟩ :
          Measure _) (D.slice (φ n) hw '' K) :=
          measure_mono ((D.ball_slice_subset_image (φ n) hw (hg.2.2.2.2 (φ n))
            (subset_closure D.center_mem_space) hρ₀).trans (image_mono hsub))
      _ = (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
            (L.pullback (φ n) (w - τ (L.sub (φ n))))).withDensity
          (fun q => ENNReal.ofReal (L.pullbackFun u (φ n) (w - τ (L.sub (φ n)), q.val))) K := by
          rw [← hν (φ n) w hw, (hemb (φ n) w hw).comap_apply]
      _ = ∫⁻ q in K, ENNReal.ofReal (L.pullbackFun u (φ n) (w - τ (L.sub (φ n)), q.val))
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback (φ n) (w - τ (L.sub (φ n)))) :=
          withDensity_apply _ hKm
      _ ≤ ∫⁻ _ in K, ENNReal.ofReal ε
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback (φ n) (w - τ (L.sub (φ n)))) := by
          refine setLIntegral_mono measurable_const fun q hq => ENNReal.ofReal_le_ofReal ?_
          have h := hdens' q hq
          rw [Real.dist_eq, abs_lt] at h
          linarith [hneg q (hKO hq), h.2]
      _ = ENNReal.ofReal ε * riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
            (L.pullback (φ n) (w - τ (L.sub (φ n)))) K := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ε * V := by gcongr
  exact lt_irrefl m (hle.trans_lt hεV)

/-- **The limit density is positive on a compact product neighbourhood of `(0, centre)`** (the
headline of lane L4b-2, the input of Air's CP-M; Bamler, Claim 9.23.2). Under IC-45's hypotheses
(the original flows are Ricci flows on a time interval containing `[(s + t)/2, t]`; `u ≥ 0` smooth,
solving the conjugate heat equation, with chart-image slice masses at most `M₀`) and the stage
identity `hemb`, `hν` of the chart densities, IC-45's limit `v` along `φ`
(`LocalFlowLimit.exists_density_smooth_limit`) is positive on `[a, b] × closure O` for some
`a < 0 < b` with `[a, b]` in the window and some open neighbourhood `O` of the centre with compact
closure: S5 (`exists_pos_density_limit`) on a connected relatively compact ball `O` of the
domain, then the strong maximum principle at `σ₀ = 0`
(`LocalFlowLimit.pos_on_ball_of_density_limit_pos`). -/
theorem exists_density_limit_pos_nhds [∀ i, SigmaCompactSpace (M i)]
    [NeZero (Module.finrank ℝ E)] (D : Realization P C J H L τ xInf xs)
    {Dt : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) Dt))
    (hslab : Icc ((s + t) / 2) t ⊆ Dt.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ Dt.regular)
    (u : ∀ i, ℝ → M i → ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo ((s + t) / 2) t ×ˢ univ))
    (hPDE : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x,
      HasDerivAt (fun σ' => u (L.sub k) σ' x)
        (-(laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x -
          metricScalarAt (g (L.sub k) σ) x * u (L.sub k) σ x)) σ)
    (hu0 : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x, 0 ≤ u (L.sub k) σ x)
    (hmass : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t,
      ∫⁻ x in Subtype.val '' (L.chart k '' (L.domain : Set L.Q)), ENNReal.ofReal (u (L.sub k) σ x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (M (L.sub k)) (g (L.sub k) σ) ≤ ENNReal.ofReal M₀)
    (hemb : ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw))
    (hν : ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback k (w - τ (L.sub k)))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun u k (w - τ (L.sub k), q.val))) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.Q → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ v
        (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)) ∧
      (∀ K, K ⊆ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q) → IsCompact K →
        TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K) ∧
      (∀ z ∈ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q), 0 ≤ v z) ∧
      ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ Icc a b ⊆ Ioo ((s + t) / 2) t ∧
        ∃ O : Set L.domain, IsOpen O ∧ (⟨L.center, L.center_mem⟩ : L.domain) ∈ O ∧
          IsCompact (closure O) ∧ ∀ σ ∈ Icc a b, ∀ q ∈ closure O, 0 < v (σ, q.val) := by
  obtain ⟨φ, v, hφ, hvs, -, hvu, -, hvpde, hv0⟩ :=
    L.exists_density_smooth_limit hS hslab hreg u hM₀ hu hPDE hu0 hmass
  have h0 : (0 : ℝ) ∈ Ioo ((s + t) / 2) t := by
    have h := D.sub_time_mem_Ioo D.time_mem
    rwa [sub_self] at h
  obtain ⟨ρ₁, hρ₁, hB⟩ := L.exists_ball ⟨L.center, L.center_mem⟩
  obtain ⟨B⟩ := hB ρ₁ hρ₁ le_rfl
  obtain ⟨q₀, hq₀, hpos⟩ := D.exists_pos_density_limit u hemb hν hφ hvs.continuousOn hvu
    B.opens B.opens.isOpen B.mem
  obtain ⟨-, ε, hε, hεpos⟩ := L.pos_on_ball_of_density_limit_pos hvs hvpde hv0 h0 B hq₀ hpos
  have hb : 0 < min ε t / 2 := half_pos (lt_min hε h0.2)
  refine ⟨φ, v, hφ, hvs, hvu, hv0, (s + t) / 4, min ε t / 2, by linarith [h0.1], hb, ?_,
    B.opens, B.opens.isOpen, B.mem, B.isCompact_closure, fun σ hσ q hq => ?_⟩
  · intro σ hσ
    exact ⟨by linarith [hσ.1, h0.1], hσ.2.trans_lt (by linarith [min_le_right ε t, h0.2])⟩
  · refine hεpos (σ, q.val) ⟨⟨⟨by linarith [hσ.1, h0.1], ?_⟩, ?_⟩, closure_subtype.1 hq⟩
    · exact hσ.2.trans_lt (by linarith [min_le_right ε t, h0.2])
    · change σ < 0 + ε
      linarith [hσ.2, min_le_left ε t]

end Density

end Realization

end Lemma923Map

end SmoothConvergence

end Bamler.MetricFlow
