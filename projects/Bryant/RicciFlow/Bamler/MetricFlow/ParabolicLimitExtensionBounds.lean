/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionDensity
import RicciFlow.Bamler.MetricFlow.Lemma923RStar
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import DifferentialGeometry.Geometry.Metric.Comparison.IntrinsicBallImage
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison

/-!
# Theorem 9.24, lane B6: Definition 9.20's clauses at stage points, and the `r_*` of Lemma 9.23

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4, the proof
of Theorem 9.24 (`Thm_conv_parab_nbhd`), TeX `synthflow31-arxiv-2.tex` l.6232–6273. Lane B6
(with B6a), checkpoint B6-2: the bounds W1 and W of the B6 plan (§1.4, §2.2), the input of the
open–closed argument ("by iterating Claim 9.24.1 and the uniformity statement of Lemma 9.23",
l.6266), in the form of the lead's Q3 decision (the related development review notes): the scale is an input bounded
by data fixed before the subsequence.

Write `ψ′_k(σ, y) = φ_k(ι_k y, t_k + σ)` for the stage points, `B′ = B_{g′_0}(x′, r′)` for a
stage ball at `σ = 0` with `r′ < r`, `W_m = [a + m, b - m] ∋ 0` for a shrunken window, and
`Λ = 2 exp(2 ⌊H/4⌋² max(C, 0) (b - a))` for the distortion constant.

## Main results

- `exists_regularClauses_scale`: scales `ρ > 0` with `4ρ² < m`, `4ρ² C ≤ 1` and
  `2ρ √Λ + r′ < r` exist; the bounds involve only `H`, `C`, the window and the margins.
- `ParabolicStage.eventually_regularClauses` (W1; R-B1R A3): for such a `ρ`, for all large `k`, at
  every `ψ′_k(σ, y)`, `σ ∈ W_m`, `y ∈ B′`: `P(ψ′_k(σ, y); ρ)` is unscathed in `R^{sub k}` and
  `|Rm| ≤ ρ⁻²` on it (Definition 9.20).
- `ParabolicStage.exists_le_regularBallVolume` (the stage's volume bound): for such a `ρ` there is
  `α_v > 0` (depending on the stage) with `|B(ψ′_k(σ, y), ρ)| ≥ α_v` for all large `k`.
- `ParabolicStage.exists_witness`: a Definition 9.20 witness at a within-limit `z` of the stage
  points `ψ′_{μ k}(σ, y)`, along `St.sub ∘ μ`, with scale `ρ` and these points, given positive
  volume `liminf`.
- `ParabolicStage.exists_rStar` (W; TeX l.6266, the uniformity statement of Lemma 9.23): for every
  `α > 0` bounding `ρ`, `H` and the margin, one `r_* > 0` (that of `lemma923RStarMargin` at
  `(H, α)`) serves every further subsequence `St.sub ∘ μ`, every `(σ, y) ∈ W_m × B′` and every
  within-limit `z` of the stage points with volume `liminf ≥ α` and density eventually `≥ α`:
  `z` is regular, lies in `R*` of `St.sub ∘ μ`, and `P°(z; r_*, -r_*², T)` is unscathed in `R^∞`
  and lies in that `R*` for `T ≤ r_*²` below a time of `I^∞`.
- `ParabolicStage.mem_smoothSet_center`: `x_∞ ∈ R*` of every `St.sub ∘ φ` (the `hR` of B6.T0).

## Route (proof repairs are routes, not grounds)

- W1. For large `k`, on `B̄_{g′_0}(x′, R)`, `R < r`: `g′_0 ≤ 2 ι_k^* g^k_{t_k}` (`metric_tendsto`
  at order `0`), and `g^k_{t_k} ≤ (Λ/2) g^k_{t_k+σ}` at stage points (the metric distortion
  `ChartCutoff.metric_inner_le_of_curvDerivNorm_le` under `|Rm| ≤ C` from `hP` and
  `image_subset`, and `dim ≤ ⌊H/4⌋`). DG's ball-image lemma then puts `B_{g^k}(ι_k y, 2ρ)` inside
  `ι_k(B̄_{g′_0}(x′, R))`: it is relatively compact and consists of stage points, where `hP`
  bounds `|Rm|`. G2 (`regularClauses_of_bounds`) gives the clauses at `ρ`.
- The stage volume: `ι_k(B_{g′_0}(y, ρ/√Λ)) ⊆ B_{g^k}(ι_k y, ρ)`, with volume at least
  `Λ^{-n/2} |B_{g′_0}(y, ρ/√Λ)|`, bounded below on the compact `closure B′`.
- W. The witness of `exists_witness`, then `lemma923RStarMargin` at `(H, α)`; the margins come
  from the window's room (`ha`, `hb`) and `z`'s time `t_∞ + σ`.

## Deviations from the plan (B6 PLAN §1.4), after the lead's Q3 decision

- W1 takes the scale `ρ` as a hypothesis and has no volume clause. Its compact `K` is replaced by
  `W_m × B′`, on which the bounds are uniform. The volume is a separate lemma
  (`exists_le_regularBallVolume`, a stage-dependent constant, for B6.T0 and Q5), and W takes the
  volume `liminf` as a hypothesis (the floor from `R^∞`, worker F) as well as the density.
- W takes the further subsequence `μ` (the plan's `φ ∘ ψ`) and the stage points directly; the
  density bound is a hypothesis (from `v′ ≥ 2α`, or from `½ v^∞(z)` by 0a and Claim (a)).
- W1 takes `hS` (for `dim ≤ ⌊H/4⌋`); `mem_smoothSet_center` is new (T0's `hR`).

## Labels

Every declaration is **P**. No D, no K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

attribute [local instance] borelOf

/-! ## Helpers -/

/-- Volumes of the balls of a fixed radius about the points of a compact set are bounded below by
a positive constant (the volume measure charges open sets). -/
private theorem exists_pos_le_volume_riemannianBallOf {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : SmoothRiemannianMetric (𝓡 n) M) {S : Set M} (hS : IsCompact S)
    {r : ℝ} (hr : 0 < r) :
    ∃ β : ℝ, 0 < β ∧ ∀ y ∈ S,
      ENNReal.ofReal β ≤ riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g y r) := by
  have : (riemannianVolumeMeasure (𝓡 n) M g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  have key := hS.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun β y => ENNReal.ofReal β ≤ riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g y r))
    fun y₀ _ => by
      have hy₀ : y₀ ∈ riemannianBallOf g y₀ (r / 2) := by
        change riemannianEDistOf g y₀ y₀ < _
        rw [riemannianEDistOf_self]
        exact ENNReal.ofReal_pos.2 (half_pos hr)
      obtain ⟨β₀, -, hβ₀, hβ₀lt⟩ := ENNReal.lt_iff_exists_real_btwn.1
        ((LocalFlowLimitAdapter.isOpen_riemannianBallOf g y₀ _).measure_pos
          (riemannianVolumeMeasure (𝓡 n) M g) ⟨y₀, hy₀⟩)
      filter_upwards [prod_mem_nhds (Iio_mem_nhds (ENNReal.ofReal_pos.1 hβ₀))
        ((LocalFlowLimitAdapter.isOpen_riemannianBallOf g y₀ (r / 2)).mem_nhds hy₀)] with
        ⟨β, y⟩ ⟨hβ, hy⟩
      refine (ENNReal.ofReal_le_ofReal (le_of_lt hβ)).trans
        (hβ₀lt.le.trans (measure_mono fun z (hz : riemannianEDistOf g y₀ z < _) => ?_))
      change riemannianEDistOf g y z < ENNReal.ofReal r
      calc riemannianEDistOf g y z ≤ riemannianEDistOf g y y₀ + riemannianEDistOf g y₀ z :=
            riemannianEDistOf_triangle g y y₀ z
        _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) :=
            ENNReal.add_lt_add (by rw [riemannianEDistOf_comm]; exact hy) hz
        _ = ENNReal.ofReal r := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  obtain ⟨β, hβ, hβ0⟩ := ((key.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨β, hβ0, hβ⟩

/-- **The scales of W1 exist** (lead's Q3 decision): for `m > 0` and `r′ < r` there is `ρ > 0`
with `4ρ² < m`, `4ρ² C ≤ 1` and `2ρ √Λ + r′ < r`, `Λ = 2 exp(2 ⌊H/4⌋² max(C, 0) (b - a))`. The
three bounds involve only `H`, `C`, the window `[a, b]` and the margins `m`, `r - r′`. -/
theorem exists_regularClauses_scale (H : ℝ≥0) (Cc a b : ℝ) {m r' r : ℝ} (hm : 0 < m)
    (hr : r' < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ 4 * ρ ^ 2 < m ∧ 4 * ρ ^ 2 * Cc ≤ 1 ∧
      2 * ρ * Real.sqrt (2 * Real.exp (2 * ((⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 * max Cc 0) * (b - a))) +
        r' < r := by
  set c := Real.sqrt (2 * Real.exp (2 * ((⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 * max Cc 0) * (b - a)))
  have h1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), 4 * ρ ^ 2 < m :=
    ((by fun_prop : Continuous fun ρ : ℝ => 4 * ρ ^ 2).tendsto' 0 0 (by simp)).eventually
      (Iio_mem_nhds hm)
  have h2 : ∀ᶠ ρ in 𝓝 (0 : ℝ), 4 * ρ ^ 2 * Cc < 1 :=
    ((by fun_prop : Continuous fun ρ : ℝ => 4 * ρ ^ 2 * Cc).tendsto' 0 0 (by simp)).eventually
      (Iio_mem_nhds one_pos)
  have h3 : ∀ᶠ ρ in 𝓝 (0 : ℝ), 2 * ρ * c + r' < r :=
    ((by fun_prop : Continuous fun ρ : ℝ => 2 * ρ * c + r').tendsto' 0 r' (by simp)).eventually
      (Iio_mem_nhds hr)
  obtain ⟨ρ, ⟨⟨e1, e2⟩, e3⟩, e4⟩ := ((((h1.and h2).and h3).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨ρ, e4, e1, e2.le, e3⟩

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- Times of the open window are interior chart times of the stage charts. -/
private theorem ParabolicStage.mem_interior_times
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (k : ℕ) {σ : ℝ} (hσ : σ ∈ Ioo a b) :
    ((xs (St.sub k)).time : ℝ) + σ ∈ interior (St.chart k).times :=
  interior_maximal (t := Ioo (((xs (St.sub k)).time : ℝ) + a) ((xs (St.sub k)).time + b))
    (fun s hs => by
      simpa using St.times_mem k (s - (xs (St.sub k)).time)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    isOpen_Ioo ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

/-- Times of the open window are relatively interior chart times of the stage charts. -/
private theorem ParabolicStage.mem_openTimes
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (k : ℕ) {σ : ℝ} (hσ : σ ∈ Ioo a b) :
    ((xs (St.sub k)).time : ℝ) + σ ∈ (St.chart k).openTimes :=
  ⟨interior_subset (St.mem_interior_times k hσ),
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (St.mem_interior_times k hσ))⟩

/-- The base-time chart point of the centre is `x_{sub k}` (`center_eq`, at `σ = 0`). -/
private theorem ParabolicStage.toSpaceTime_center_eq
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (k : ℕ)
    (h : ((xs (St.sub k)).time : ℝ) + 0 ∈ (St.chart k).times) :
    (St.chart k).toSpaceTime (St.toCarrier k ⟨St.center, St.center_mem⟩, ⟨_, h⟩) =
      xs (St.sub k) :=
  Eq.trans (congrArg (fun u : (St.chart k).times =>
    (St.chart k).toSpaceTime (St.toCarrier k ⟨St.center, St.center_mem⟩, u))
    (Subtype.ext (add_zero _))) (St.center_eq k (by simpa using h))

/-- The closed stage balls `B̄_{g′_0}(x′, R)`, `0 < R < r`, are compact (`St.ball`). -/
private theorem ParabolicStage.isCompact_riemannianClosedBallOf
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {R : ℝ} (hR0 : 0 < R) (hR : R < r) :
    IsCompact (riemannianClosedBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ R) :=
  (St.ball _ (by linarith : (R + r) / 2 < r)).1.of_isClosed_subset
    (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) fun _ hq => subset_closure
      (lt_of_le_of_lt hq ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)))

/-- `|Rm| ≤ C` at stage chart points of the open window, from `hP` (`image_subset`). -/
private theorem ParabolicStage.curvDerivNorm_le_of_rmBoundedOn
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {k : ℕ}
    {h : xs (St.sub k) ∈ (P (some (St.sub k))).flow.regularPart} {Cc : ℝ}
    (hRm : (regularSpacetime hI hIn hcompat (some (St.sub k))).RmBoundedOn
      ((regularSpacetime hI hIn hcompat (some (St.sub k))).openParabolicNbhd ⟨xs (St.sub k), h⟩
        D Tm Tp) Cc) {σ : ℝ} (hσ : σ ∈ Ioo a b) (q : St.domain) :
    curvDerivNorm 0 ((St.chart k).metric (((xs (St.sub k)).time : ℝ) + σ)) (St.toCarrier k q) ≤
      Cc := by
  obtain ⟨w, hw, hwe⟩ := St.image_subset k q σ (St.times_mem k σ (Ioo_subset_Icc_self hσ))
    (Ioo_subset_Icc_self hσ)
  refine hRm _ ⟨St.chart k, rfl⟩ (St.toCarrier k q, ⟨_, St.mem_openTimes k hσ⟩) ?_
  convert hw using 1
  exact Subtype.ext hwe.symm

/-- **The metric comparison on a stage** (W1's constant). For large `k`, at every `σ ∈ W_m` and
every point of `B̄_{g′_0}(x′, R)`, `0 < R < r`, `g′_0 ≤ Λ ι_k^* g^k_{t_k+σ}` and
`ι_k^* g^k_{t_k+σ} ≤ Λ g′_0`: `metric_tendsto` at `σ = 0` and the metric distortion along the
chart flow under `|Rm| ≤ C` (`hP`), with `dim ≤ ⌊H/4⌋` (`dim_le_floor_of_isHConcentrated`). -/
private theorem ParabolicStage.eventually_inner_comparison {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {Cc : ℝ}
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc)
    {m R : ℝ} (ham : a + m ≤ 0) (hbm : 0 ≤ b - m) (hm : 0 < m) (hR0 : 0 < R) (hR : R < r) :
    ∀ᶠ k in atTop, ∀ σ ∈ Icc (a + m) (b - m),
      ∀ q ∈ riemannianClosedBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ R,
      ∀ w : TangentSpace (𝓡 St.dim) q,
        (St.limit 0).inner q w w ≤
          2 * Real.exp (2 * ((⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 * max Cc 0) * (b - a)) *
            ((St.chart k).metric (((xs (St.sub k)).time : ℝ) + σ)).inner (St.toCarrier k q)
              (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) q w)
              (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) q w) ∧
        ((St.chart k).metric (((xs (St.sub k)).time : ℝ) + σ)).inner (St.toCarrier k q)
            (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) q w)
            (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) q w) ≤
          2 * Real.exp (2 * ((⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 * max Cc 0) * (b - a)) *
            (St.limit 0).inner q w w := by
  have ha0 : a < 0 := by linarith
  have hb0 : 0 < b := by linarith
  have hL := St.isCompact_riemannianClosedBallOf hR0 hR
  filter_upwards [St.metric_tendsto _ hL 0 (1 - 2⁻¹) (by norm_num),
    St.strictMono_sub.tendsto_atTop.eventually hP] with k hk hPk σ hσ q hq w
  obtain ⟨hreg, -, hRm⟩ := hPk
  set t := ((xs (St.sub k)).time : ℝ) with ht
  set E := Real.exp (2 * ((⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 * max Cc 0) * (b - a))
  have hE : 0 < E := Real.exp_pos _
  -- the dimension bound
  have hdim : (St.chart k).dim ≤ ⌊(H : ℝ) / 4⌋₊ :=
    (St.chart k).dim_le_floor_of_isHConcentrated (hS.ordConnected_times (some (St.sub k)))
      (by rw [hS.times_eq]; exact hS.leftOpen (some (St.sub k))) (hS.hConcentrated _)
      (hS.almostAlwaysIntrinsic _) (St.toCarrier k ⟨St.center, St.center_mem⟩)
      (xs (St.sub k)).time (by simpa using St.times_mem k 0 ⟨ha0.le, hb0.le⟩)
      (mem_interior_iff_mem_nhds.mp (by simpa using St.mem_interior_times k ⟨ha0, hb0⟩))
  -- the metric distortion along the chart flow between `t_k` and `t_k + σ`
  have hT1 : ∀ s ∈ Icc (a + m / 2) (b - m / 2), ∀ s' ∈ Icc (a + m / 2) (b - m / 2),
      ∀ v : TangentSpace (𝓡 (St.chart k).dim) (St.toCarrier k q),
      ((St.chart k).metric (t + s)).inner (St.toCarrier k q) v v ≤
        E * ((St.chart k).metric (t + s')).inner (St.toCarrier k q) v v := by
    intro s hs s' hs' v
    have h := ChartCutoff.metric_inner_le_of_curvDerivNorm_le (St.chart k).metric
      (St.chart k).isRicciFlowOn (t₁ := t + (a + m / 2)) (t₂ := t + (b - m / 2))
      (by linarith) (fun τ hτ => by
        simpa [ht] using St.times_mem k (τ - t) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
      (x := St.toCarrier k q) (K := max Cc 0) (fun τ hτ => by
        have h := St.curvDerivNorm_le_of_rmBoundedOn hRm
          (σ := τ - t) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ q
        rw [add_sub_cancel] at h
        exact h.trans (le_max_left _ _))
      (s := t + s) (t := t + s') ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ v
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (metric_inner_self_nonneg _ _ _))
    rw [finrank_euclideanSpace_fin]
    have hn : ((St.chart k).dim : ℝ) ^ 2 ≤ (⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdim) 2
    have hK : 0 ≤ max Cc 0 := le_max_right _ _
    have h1 : ((St.chart k).dim : ℝ) ^ 2 * max Cc 0 ≤ (⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 * max Cc 0 :=
      mul_le_mul_of_nonneg_right hn hK
    have h2 : 0 ≤ ((St.chart k).dim : ℝ) ^ 2 * max Cc 0 := by positivity
    have h3 : t + (b - m / 2) - (t + (a + m / 2)) ≤ b - a := by linarith
    have h4 : 0 ≤ t + (b - m / 2) - (t + (a + m / 2)) := by linarith
    nlinarith
  have h0 : (0 : ℝ) ∈ Icc (a + m / 2) (b - m / 2) := ⟨by linarith, by linarith⟩
  have hσ' : σ ∈ Icc (a + m / 2) (b - m / 2) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  obtain ⟨h1, h2⟩ := inner_comparison_of_metricDerivNormSupOn_lt hL (by norm_num : (1 : ℝ) < 2)
    (hk 0 ⟨ha0.le, hb0.le⟩) hq w
  rw [localPullMetric_inner] at h1 h2
  have h3 := hT1 0 h0 σ hσ' (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) q w)
  have h4 := hT1 σ hσ' 0 h0 (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) q w)
  have h5 := metric_inner_self_nonneg (St.limit 0) q w
  constructor <;> nlinarith

/-! ## W1: Definition 9.20's clauses at stage points -/

/-- **B6.W1: Definition 9.20's clauses at stage points, at a scale fixed before the stage**
(R-B1R A3, the stage's `|Rm|` bound; TeX l.6266; the lead's Q3 decision). Let `0 ∈ W_m =
[a + m, b - m]` and `ρ > 0` with `4ρ² < m`, `4ρ² C ≤ 1` and `2ρ √Λ + r′ < r`
(`Λ = 2 exp(2 ⌊H/4⌋² max(C, 0) (b - a))`; such `ρ` exist by `exists_regularClauses_scale`).
Then for all large `k`, at every stage point `ψ′_k(σ, y) = φ_k(ι_k y, t_k + σ)` with `σ ∈ W_m`
and `y ∈ B_{g′_0}(x′, r′)`: `P(ψ′_k(σ, y); ρ)` is unscathed in `R^{sub k}` and `|Rm| ≤ ρ⁻²` on it.
Route: the comparison `g′_0 ≤ Λ ι_k^* g^k_{t_k+σ}`, DG's ball-image lemma for
`B_{g^k}(ι_k y, 2ρ) ⊆ ι_k(B̄_{g′_0}(x′, R))`, `|Rm| ≤ C ≤ (2ρ)⁻²` there by `hP`, and G2. -/
theorem ParabolicStage.eventually_regularClauses {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {Cc : ℝ}
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc)
    {m r' ρ : ℝ} (ham : a + m ≤ 0) (hbm : 0 ≤ b - m) (hρ : 0 < ρ) (hρm : 4 * ρ ^ 2 < m)
    (hρC : 4 * ρ ^ 2 * Cc ≤ 1)
    (hρr : 2 * ρ * Real.sqrt (2 * Real.exp (2 * ((⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 * max Cc 0) *
      (b - a))) + r' < r) :
    ∀ᶠ k in atTop, ∀ σ ∈ Icc (a + m) (b - m),
      ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r',
      ∃ hp : ((xs (St.sub k)).time : ℝ) + σ ∈ (St.chart k).times,
        RegularUnscathed hI hIn hcompat (some (St.sub k))
            ((St.chart k).toSpaceTime (St.toCarrier k y, ⟨_, hp⟩)) ρ ∧
          RegularCurvatureBound hI hIn hcompat (some (St.sub k))
            ((St.chart k).toSpaceTime (St.toCarrier k y, ⟨_, hp⟩)) ρ := by
  rcases le_or_gt r' 0 with hr'0 | hr'0
  · refine Eventually.of_forall fun k σ _ y (hy : riemannianEDistOf _ _ y < _) =>
      absurd hy (not_lt.2 ?_)
    rw [ENNReal.ofReal_of_nonpos hr'0]
    exact zero_le
  set Λ := 2 * Real.exp (2 * ((⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 * max Cc 0) * (b - a)) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hm : 0 < m := lt_of_le_of_lt (by positivity) hρm
  set R := (2 * ρ * Real.sqrt Λ + r' + r) / 2 with hRdef
  have hRr : R < r := by linarith
  have hR' : Real.sqrt Λ * (2 * ρ) + r' < R := by linarith
  have hR0 : 0 < R := by have := Real.sqrt_nonneg Λ; nlinarith
  have hL := St.isCompact_riemannianClosedBallOf hR0 hRr
  have hCc : Cc ≤ ((2 * ρ) ^ 2)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    linarith [show Cc * (2 * ρ) ^ 2 = 4 * ρ ^ 2 * Cc by ring]
  filter_upwards [St.eventually_inner_comparison hS hP ham hbm hm hR0 hRr,
    St.strictMono_sub.tendsto_atTop.eventually hP] with k hk hPk σ hσ y hy
  obtain ⟨hreg, -, hRm⟩ := hPk
  have : Nonempty St.domain := ⟨y⟩
  have : LocallyCompactSpace St.domain := Manifold.locallyCompact_of_finiteDimensional (𝓡 St.dim)
  have : LocallyCompactSpace (St.chart k).Carrier :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 (St.chart k).dim)
  set t := ((xs (St.sub k)).time : ℝ) with ht
  have hσab : σ ∈ Ioo a b := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hs : t + σ ∈ (St.chart k).times := St.times_mem k σ (Ioo_subset_Icc_self hσab)
  let Φ := partialDiffeomorphOfInjOnOpen (St.toCarrier k) isOpen_univ
    ((St.isLocalDiffeomorph k).isLocalDiffeomorphOn _) (St.injective k).injOn
  -- the chart ball of radius `2ρ` lies in the image of the compact stage ball
  have hball : riemannianBallOf ((St.chart k).metric (t + σ)) (St.toCarrier k y) (2 * ρ) ⊆
      St.toCarrier k '' riemannianClosedBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ R :=
    PartialDiffeomorph.riemannianBallOf_subset_image_of_metric_lower (St.limit 0)
      ((St.chart k).metric (t + σ)) Φ (C := Real.sqrt Λ) (Real.sqrt_nonneg _) hL
      (fun _ _ => mem_univ _) (fun q hq w => by
        rw [Real.sq_sqrt hΛ0.le]; exact (hk σ hσ q hq w).1) hy hR'
  have hKc := hL.image (St.isLocalDiffeomorph k).contMDiff.continuous
  -- the window of the chart bounds lies in the open window of the stage
  have hwin : ∀ s' ∈ Icc (t + σ - (2 * ρ) ^ 2) (t + σ + (2 * ρ) ^ 2), s' - t ∈ Ioo a b :=
    fun s' hs' => ⟨by linarith [hs'.1, hσ.1], by linarith [hs'.2, hσ.2]⟩
  have hw : Icc (t + σ - (2 * ρ) ^ 2) (t + σ + (2 * ρ) ^ 2) ⊆ (St.chart k).openTimes :=
    fun s' hs' => by simpa [ht] using St.mem_openTimes k (hwin s' hs')
  have hb : ((St.chart k).toChartFlow (St.toCarrier k y) (t + σ)).Bounds (2 * ρ) 0 := by
    refine ⟨(St.chart k).isRicciFlowOn.mono fun s' hs' => (hw hs').1,
      hKc.of_isClosed_subset isClosed_closure (closure_minimal hball hKc.isClosed), ?_,
      by simp⟩
    intro s' hs' z hz
    obtain ⟨q, -, rfl⟩ := hball hz
    obtain ⟨σ', rfl⟩ : ∃ σ', s' = t + σ' := ⟨s' - t, by ring⟩
    exact (St.curvDerivNorm_le_of_rmBoundedOn hRm (by simpa using hwin _ hs') q).trans hCc
  obtain ⟨-, hU, hR, -⟩ := regularClauses_of_bounds hI hIn hcompat (St.chart k)
    (St.toCarrier k y) hs (by positivity) hb hw
  rw [show 2 * ρ / 2 = ρ by ring] at hU hR
  exact ⟨hs, hU, hR⟩

attribute [-instance] Subtype.instMeasurableSpace in
/-- **The stage's volume bound at a scale of W1** (R-B1R A3; for B6.T0 and the lead's Q5 route).
Under W1's spatial bound, there is `α_v > 0`, depending on the stage, such that for all large `k`,
at every stage point `ψ′_k(σ, y)`, `σ ∈ W_m`, `y ∈ B_{g′_0}(x′, r′)`, `|B(ψ′_k(σ, y), ρ)| ≥ α_v`
in `R^{sub k}`. Route: `ι_k(B_{g′_0}(y, ρ/√Λ)) ⊆ B_{g^k}(ι_k y, ρ)` (`ι_k^* g^k ≤ Λ g′_0`), whose
volume is that of `ι_k^* g^k` (`ι_k` is an injective local isometry for it), at least
`Λ^{-n/2} |B_{g′_0}(y, ρ/√Λ)|`, bounded below on the compact `closure B_{g′_0}(x′, r′)`. -/
theorem ParabolicStage.exists_le_regularBallVolume {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {Cc : ℝ}
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc)
    {m r' ρ : ℝ} (ham : a + m ≤ 0) (hbm : 0 ≤ b - m) (hm : 0 < m) (hρ : 0 < ρ)
    (hρr : 2 * ρ * Real.sqrt (2 * Real.exp (2 * ((⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 * max Cc 0) *
      (b - a))) + r' < r) :
    ∃ αv : ℝ, 0 < αv ∧ ∀ᶠ k in atTop, ∀ σ ∈ Icc (a + m) (b - m),
      ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r',
      ∃ hp : ((xs (St.sub k)).time : ℝ) + σ ∈ (St.chart k).times,
        ENNReal.ofReal αv ≤ regularBallVolume hI hIn hcompat (some (St.sub k))
          ((St.chart k).toSpaceTime (St.toCarrier k y, ⟨_, hp⟩)) ρ := by
  rcases le_or_gt r' 0 with hr'0 | hr'0
  · refine ⟨1, one_pos, Eventually.of_forall fun k σ _ y (hy : riemannianEDistOf _ _ y < _) =>
      absurd hy (not_lt.2 ?_)⟩
    rw [ENNReal.ofReal_of_nonpos hr'0]
    exact zero_le
  have : SigmaCompactSpace St.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 St.dim) St.domain.isOpen)
  have : BorelSpace St.domain := borelSpace_borelOf _
  set Λ := 2 * Real.exp (2 * ((⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 * max Cc 0) * (b - a)) with hΛ
  have hΛ1 : 1 ≤ Real.sqrt Λ := by
    rw [Real.one_le_sqrt]
    have := Real.add_one_le_exp (2 * ((⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 * max Cc 0) * (b - a))
    have : 0 ≤ 2 * ((⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 * max Cc 0) * (b - a) := by
      have := le_max_right Cc 0
      have : 0 ≤ b - a := by linarith
      positivity
    linarith
  have hΛ0 : 0 < Λ := by positivity
  have hρΛ : 0 ≤ 2 * ρ * Real.sqrt Λ := by positivity
  set R := (2 * ρ * Real.sqrt Λ + r' + r) / 2 with hRdef
  have hRr : R < r := by linarith
  have hRr' : r' < R := by linarith
  have hR0 : 0 < R := by linarith
  have hδ : ρ / Real.sqrt Λ + r' < R := by
    have : ρ / Real.sqrt Λ ≤ ρ := div_le_self hρ.le hΛ1
    nlinarith
  -- a lower bound of the `g′_0`-volumes of the balls of radius `ρ/√Λ` about `B′`
  obtain ⟨β₀, hβ₀, hvol⟩ := exists_pos_le_volume_riemannianBallOf (St.limit 0)
    (St.ball r' (by linarith)).1 (r := ρ / Real.sqrt Λ) (div_pos hρ (by linarith))
  set c := Real.sqrt (Λ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin St.dim)))
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  refine ⟨β₀ / c, div_pos hβ₀ hc0, ?_⟩
  filter_upwards [St.eventually_inner_comparison hS hP ham hbm hm hR0 hRr] with k hk σ hσ y hy
  have : Nonempty St.domain := ⟨y⟩
  set t := ((xs (St.sub k)).time : ℝ)
  have hσab : σ ∈ Ioo a b := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hso := St.mem_openTimes k hσab
  set h := (St.chart k).metric (t + σ)
  set f := St.toCarrier k
  have hf := St.isLocalDiffeomorph k
  let Φ := partialDiffeomorphOfInjOnOpen f isOpen_univ (hf.isLocalDiffeomorphOn _)
    (St.injective k).injOn
  set S := riemannianBallOf (St.limit 0) y (ρ / Real.sqrt Λ)
  have hSo : IsOpen S := LocalFlowLimitAdapter.isOpen_riemannianBallOf _ y _
  -- points near `y` lie in the compact stage ball
  have hyL : ∀ z, riemannianEDistOf (St.limit 0) y z ≤ ENNReal.ofReal (R - r') →
      z ∈ riemannianClosedBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ R := fun z hz => by
    change riemannianEDistOf _ _ z ≤ _
    calc riemannianEDistOf (St.limit 0) ⟨St.center, St.center_mem⟩ z
        ≤ riemannianEDistOf (St.limit 0) ⟨St.center, St.center_mem⟩ y +
            riemannianEDistOf (St.limit 0) y z := riemannianEDistOf_triangle _ _ _ _
      _ ≤ ENNReal.ofReal r' + ENNReal.ofReal (R - r') := add_le_add hy.le hz
      _ = ENNReal.ofReal R := by
          rw [← ENNReal.ofReal_add hr'0.le (by linarith), add_sub_cancel]
  have hSR : ENNReal.ofReal (ρ / Real.sqrt Λ) ≤ ENNReal.ofReal (R - r') :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hSL : ∀ z ∈ S, z ∈ riemannianClosedBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ R :=
    fun z hz => hyL z (le_of_lt (lt_of_lt_of_le hz hSR))
  -- `ι_k(S) ⊆ B_{g^k}(ι_k y, ρ)`
  have himg : f '' S ⊆ riemannianBallOf h (f y) ρ := by
    rintro _ ⟨z, hz, rfl⟩
    have hd := PDE.RicciFlow.Perelman.KappaSolutions.edistOf_map_le_of_metric_upper_on_ball
      (St.limit 0) h Φ y z (R := R - r') (L := Real.sqrt Λ) (by linarith) (by linarith)
      (fun _ _ => mem_univ _) (fun x hx w => by
        rw [Real.sq_sqrt hΛ0.le]; exact (hk σ hσ x (hyL x hx) w).2) (lt_of_lt_of_le hz hSR)
    change riemannianEDistOf h (f y) (f z) < ENNReal.ofReal ρ
    calc riemannianEDistOf h (f y) (f z)
        ≤ ENNReal.ofReal (Real.sqrt Λ) * riemannianEDistOf _ y z := hd
      _ < ENNReal.ofReal (Real.sqrt Λ) * ENNReal.ofReal (ρ / Real.sqrt Λ) :=
          (ENNReal.mul_lt_mul_iff_right (by simp; linarith) ENNReal.ofReal_ne_top).2 hz
      _ = ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_mul (by linarith), mul_div_cancel₀ _ (by linarith)]
  -- the volume of `ι_k(S)` is that of `ι_k^* g^k` on `S`, at least `|S|_{g′_0} / c`
  have hiso := Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (localPullMetric h f hf) h f hf (St.injective k)
    (fun x w w' => localPullMetric_inner h f hf x w w') hSo.measurableSet
  have hle := volumeMeasure_restrict_le (localPullMetric h f hf) (St.limit 0) hΛ0
    hSo.measurableSet (fun x hx w => by
      rw [localPullMetric_inner]; exact (hk σ hσ x (hSL x hx) w).1)
  have hle' := Measure.le_iff'.1 hle S
  rw [Measure.restrict_apply_self, Measure.smul_apply, Measure.restrict_apply_self,
    smul_eq_mul] at hle'
  refine ⟨hso.1, le_trans ?_ (volume_ball_le_regularBallVolume hI hIn hcompat (St.chart k)
    (f y) hso ρ)⟩
  calc ENNReal.ofReal (β₀ / c) = ENNReal.ofReal β₀ / ENNReal.ofReal c :=
        ENNReal.ofReal_div_of_pos hc0
    _ ≤ riemannianVolumeMeasure (𝓡 St.dim) St.domain (localPullMetric h f hf) S := by
        refine ENNReal.div_le_of_le_mul ?_
        rw [mul_comm]
        exact (hvol y (subset_closure hy)).trans hle'
    _ = riemannianVolumeMeasure (𝓡 (St.chart k).dim) (St.chart k).Carrier h (f '' S) := hiso
    _ ≤ _ := measure_mono himg

/-! ## The witness and W -/

/-- **A Definition 9.20 witness at a within-limit of stage points** (input of W and of the
B6 headline's per-point witnesses). Let `ρ` be a scale of W1, `μ` strictly increasing,
`σ ∈ W_m`, `y ∈ B_{g′_0}(x′, r′)`, and let the stage points `ψ′_{μ k}(σ, y)` converge within `𝔉`
along `St.sub ∘ μ` to `z`, with positive volume `liminf` at scale `ρ` and `t(z)` below a time of
`I^∞`. Then they are the points of a witness at `z` of scale `ρ` in the setting along
`St.sub ∘ μ` (unscathedness and curvature from W1; the terminal clause is void). -/
theorem ParabolicStage.exists_witness {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {Cc : ℝ}
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc)
    {m r' ρ : ℝ} (ham : a + m ≤ 0) (hbm : 0 ≤ b - m) (hρ : 0 < ρ) (hρm : 4 * ρ ^ 2 < m)
    (hρC : 4 * ρ ^ 2 * Cc ≤ 1)
    (hρr : 2 * ρ * Real.sqrt (2 * Real.exp (2 * ((⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 * max Cc 0) *
      (b - a))) + r' < r)
    {μ : ℕ → ℕ} (hμ : StrictMono μ) {σ : ℝ} (hσ : σ ∈ Icc (a + m) (b - m)) {y : St.domain}
    (hy : y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r')
    {z : (P none).flow.SpaceTime} (ys : ∀ k, (P (some (St.sub (μ k)))).flow.SpaceTime)
    (hys : ∀ k (h : ((xs (St.sub (μ k))).time : ℝ) + σ ∈ (St.chart (μ k)).times),
      ys k = (St.chart (μ k)).toSpaceTime (St.toCarrier (μ k) y, ⟨_, h⟩))
    (hzc : (C.reindex (Option.map (St.sub ∘ μ))).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map (St.sub ∘ μ))) z ys o).time)
      (fun o => (extend (P := fun o => P (o.map (St.sub ∘ μ))) z ys o).point) J)
    (hvol : 0 < liminf (fun k => regularBallVolume hI hIn hcompat (some (St.sub (μ k))) (ys k) ρ)
      atTop)
    (hlater : ∃ s ∈ I none, (z.time : ℝ) < s) :
    ∃ wit : Witness (P := fun o => P (o.map (St.sub ∘ μ))) (C.reindex (Option.map (St.sub ∘ μ)))
        J (fun o => hI (o.map (St.sub ∘ μ))) (fun o => hIn (o.map (St.sub ∘ μ)))
        (fun o => hcompat (o.map (St.sub ∘ μ))) z,
      wit.scale = ρ ∧ wit.point = ys := by
  have hev := hμ.tendsto_atTop.eventually
    (St.eventually_regularClauses hS hP ham hbm hρ hρm hρC hρr)
  obtain ⟨s, hs, hzs⟩ := hlater
  have key : ∀ᶠ k in atTop,
      RegularUnscathed hI hIn hcompat (some (St.sub (μ k))) (ys k) ρ ∧
        RegularCurvatureBound hI hIn hcompat (some (St.sub (μ k))) (ys k) ρ :=
    hev.mono fun k hk => by
      obtain ⟨hp, hU, hR⟩ := hk σ hσ y hy
      rw [hys k hp]
      exact ⟨hU, hR⟩
  exact ⟨⟨ρ, hρ, ys, hzc, key.mono fun _ hk => hk.1.1, key.mono fun _ hk => hk.1,
    key.mono fun _ hk => hk.2, hvol, fun hg => absurd (hg.2 hs) (not_le.2 hzs)⟩, rfl, rfl⟩

/-- **B6.W: one `r_*` for all stage points, from `α` fixed before the stage** (TeX l.6266, "the
uniformity statement of Lemma 9.23"; the lead's Q3 decision). Let `ρ` be a scale of W1 and
`α > 0` with `α ≤ ρ ≤ α⁻¹`, `H ≤ α⁻¹` and `α ≤ m`. Then `r_* > 0` (that of `lemma923RStarMargin`
at `(H, α)`) serves every strictly increasing `μ`, every `σ ∈ W_m`, `y ∈ B_{g′_0}(x′, r′)` and
every within-limit `z` along `St.sub ∘ μ` of the stage points `ψ′_{μ k}(σ, y)` with volume
`liminf ≥ α` at scale `ρ` (from the floor of `R^∞`) and density eventually `≥ α`: `z` is regular,
lies in `R*` of `St.sub ∘ μ`, and `P°(z; r_*, -r_*², T)` is unscathed in `R^∞` and lies in that
`R*` for every `T ≤ r_*²` with `t(z) + T` at most a time of `I^∞`. Route: the witness of
`exists_witness`; its margins `α` come from the window's room (`ha`, `hb`), since
`t(z) = t_∞ + σ`. -/
theorem ParabolicStage.exists_rStar {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J) {Cc : ℝ}
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc)
    (ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    {m r' ρ : ℝ} (ham : a + m ≤ 0) (hbm : 0 ≤ b - m) (hρ : 0 < ρ) (hρm : 4 * ρ ^ 2 < m)
    (hρC : 4 * ρ ^ 2 * Cc ≤ 1)
    (hρr : 2 * ρ * Real.sqrt (2 * Real.exp (2 * ((⌊(H : ℝ) / 4⌋₊ : ℝ) ^ 2 * max Cc 0) *
      (b - a))) + r' < r)
    {α : ℝ} (hα : 0 < α) (hαρ : α ≤ ρ) (hρα : ρ ≤ α⁻¹) (hHα : (H : ℝ) ≤ α⁻¹) (hαm : α ≤ m) :
    ∃ rStar : ℝ, 0 < rStar ∧ ∀ μ : ℕ → ℕ, StrictMono μ → ∀ σ ∈ Icc (a + m) (b - m),
      ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r',
      ∀ (z : (P none).flow.SpaceTime) (ys : ∀ k, (P (some (St.sub (μ k)))).flow.SpaceTime),
      (∀ k (h : ((xs (St.sub (μ k))).time : ℝ) + σ ∈ (St.chart (μ k)).times),
        ys k = (St.chart (μ k)).toSpaceTime (St.toCarrier (μ k) y, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ μ))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ μ))) z ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ μ))) z ys o).point) J →
      ENNReal.ofReal α ≤
        liminf (fun k => regularBallVolume hI hIn hcompat (some (St.sub (μ k))) (ys k) ρ) atTop →
      (∀ᶠ k in atTop,
        α ≤ nonterminalDensity (hI (some (St.sub (μ k)))) (P (some (St.sub (μ k)))).conjugate
          (ys k)) →
      ∃ hz : z ∈ (P none).flow.regularPart,
        z ∈ smoothSet (P := fun o => P (o.map (St.sub ∘ μ))) (C.reindex (Option.map (St.sub ∘ μ)))
          J (fun o => hI (o.map (St.sub ∘ μ))) (fun o => hIn (o.map (St.sub ∘ μ)))
          (fun o => hcompat (o.map (St.sub ∘ μ))) ∧
        ∀ T ∈ Ioc 0 (rStar ^ 2), (∃ s ∈ I none, (z.time : ℝ) + T ≤ s) →
          (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨z, hz⟩ rStar (rStar ^ 2) T ∧
          Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨z, hz⟩ rStar
              (rStar ^ 2) T ⊆
            smoothSet (P := fun o => P (o.map (St.sub ∘ μ)))
              (C.reindex (Option.map (St.sub ∘ μ))) J (fun o => hI (o.map (St.sub ∘ μ)))
              (fun o => hIn (o.map (St.sub ∘ μ))) (fun o => hcompat (o.map (St.sub ∘ μ))) := by
  obtain ⟨rStar, hrStar, hR⟩ := lemma923RStarMargin.{u, v} H α hα
  refine ⟨rStar, hrStar, fun μ hμ σ hσ y hy z ys hys hzc hvol hden => ?_⟩
  have hθ : StrictMono (St.sub ∘ μ) := St.strictMono_sub.comp hμ
  have hσab : σ ∈ Icc a b := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  -- the time of `z` is `t_∞ + σ`
  have htz : (z.time : ℝ) = xInf.time + σ := by
    have h1 := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hzc).1
    have h2 := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
    refine tendsto_nhds_unique h1 (((h2.comp hθ.tendsto_atTop).add_const σ).congr fun k => ?_)
    change ((xs (St.sub (μ k))).time : ℝ) + σ = ((ys k).time : ℝ)
    rw [hys k (St.times_mem _ σ hσab)]
    rfl
  obtain ⟨sa, hsa, hsa'⟩ := ha
  obtain ⟨sb, hsb, hsb'⟩ := hb
  obtain ⟨wit, hsc, hpt⟩ := St.exists_witness hS hP ham hbm hρ hρm hρC hρr hμ hσ hy ys hys hzc
    ((ENNReal.ofReal_pos.2 hα).trans_le hvol) ⟨sb, hsb, by linarith [hσ.2]⟩
  obtain ⟨hz, hconc⟩ := hR (P := fun o => P (o.map (St.sub ∘ μ)))
    (C.reindex (Option.map (St.sub ∘ μ))) J (hS.comp_strictMono hθ) _ _ _ z wit
    (by rw [hsc]; exact hαρ) (by rw [hsc]; exact hρα) hHα (by rw [hsc, hpt]; exact hvol)
    (by rw [hpt]; exact hden) ⟨sa, hsa, by linarith [hσ.1]⟩ ⟨sb, hsb, by linarith [hσ.2]⟩
  exact ⟨hz, ⟨wit⟩, hconc⟩

/-- **`x_∞ ∈ R*` of every subsequence of a stage** (the `hR` of B6.T0, B6 PLAN §2.1): for a
stage with `a < 0 < b` and `r > 0`, and `t(x_∞)` below a time of `I^∞`, `x_∞` lies in `R*` of
`St.sub ∘ φ` for every strictly increasing `φ`. The points `x_{sub (φ k)}` are the stage points at
the centre (`center_eq`) and converge within `𝔉` to `x_∞` (`hconv`); a scale of W1
(`exists_regularClauses_scale`), the stage's volume bound and `exists_witness`. -/
theorem ParabolicStage.mem_smoothSet_center {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J) {Cc : ℝ}
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc)
    (ha0 : a < 0) (hb0 : 0 < b) (hr : 0 < r) (htop : ∃ s ∈ I none, (xInf.time : ℝ) < s)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    xInf ∈ smoothSet (P := fun o => P (o.map (St.sub ∘ φ))) (C.reindex (Option.map (St.sub ∘ φ)))
      J (fun o => hI (o.map (St.sub ∘ φ))) (fun o => hIn (o.map (St.sub ∘ φ)))
      (fun o => hcompat (o.map (St.sub ∘ φ))) := by
  have hm : 0 < min (-a) b := lt_min (by linarith) hb0
  have ham : a + min (-a) b ≤ 0 := by linarith [min_le_left (-a) b]
  have hbm : 0 ≤ b - min (-a) b := by linarith [min_le_right (-a) b]
  obtain ⟨ρ, hρ, hρm, hρC, hρr⟩ := exists_regularClauses_scale H Cc a b hm
    (by linarith : r / 2 < r)
  obtain ⟨αv, hαv, hev⟩ := St.exists_le_regularBallVolume hS hP ham hbm hm hρ hρr
  have h0 : (0 : ℝ) ∈ Icc (a + min (-a) b) (b - min (-a) b) := ⟨ham, hbm⟩
  have hc : (⟨St.center, St.center_mem⟩ : St.domain) ∈
      riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ (r / 2) := by
    change riemannianEDistOf _ _ _ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by linarith)
  have hvol : 0 < liminf (fun k => regularBallVolume hI hIn hcompat (some (St.sub (φ k)))
      (xs (St.sub (φ k))) ρ) atTop :=
    (ENNReal.ofReal_pos.2 hαv).trans_le (le_liminf_of_le (by isBoundedDefault)
      ((hφ.tendsto_atTop.eventually hev).mono fun k hk => by
        obtain ⟨hp, hk⟩ := hk 0 h0 _ hc
        rwa [St.toSpaceTime_center_eq] at hk))
  obtain ⟨wit, -, -⟩ := St.exists_witness hS hP ham hbm hρ hρm hρC hρr hφ h0 hc
    (fun k => xs (St.sub (φ k))) (fun k h => (St.toSpaceTime_center_eq _ h).symm)
    ((pointConvergesWithin_congr (extend_comp _ xInf xs) J).mp
      (hconv.comp_strictMono (St.strictMono_sub.comp hφ))) hvol htop
  exact ⟨wit⟩

end Bamler.MetricFlow.SmoothConvergence
