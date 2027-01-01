/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216NashLimitComparisonProof
import RicciFlow.Bamler.Structure.Box211NashNonpos
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPerLimitNull

/-! # `𝒩 ≤ 0` and the continuity of `𝒩` on a limit, from the null condition of that limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 22.9(a) (l.7597–7598),
with l.622 (`𝒩 ≤ 0` passes to the limit) and the limit argument of l.7598 (Bamler I,
arXiv:2008.07093, Thm 5.9, passed to the limit by Theorem 2.10).

The consumers `NoncollapsedRFLimit.nash_nonpos_of_children` (`Box211NashNonpos.lean`) and
`box216NashSliceContinuity` (`Box216NashLimitComparisonProof.lean`) use the global
`Box210NullEveryStatement` only through `box211_rowNash_tendsto`-type steps, each at the SAME
limit `L` whose entropy is studied. This file restates them over `NoncollapsedRFLimitNullAt L`
(the null condition `ν_{x;s}(𝒮*(L)_s) = 0` of `L` alone); the proofs are those of the
originals with the null condition read at `L`.

* `box211_rowNash_tendsto_of_nullAt` (**proved over `hrow`, `hlim`**).
* `Box216NashNonposOfNullAtStatement`, `box216NashNonposOfNullAt` (**proved over `hrow`,
  `hlim`**).
* `Box216NashLimitComparisonOfNullAtStatement`, `box216NashLimitComparisonOfNullAt`
  (**proved over `hrow`, `hlim`**; the two kernel-distance inputs are the proved
  `box216RowKernelWasserstein`, `box216KernelWassersteinLiminf`).
* `Box216NashSliceContinuityOfNullAtStatement`, `box216NashSliceContinuityOfNullAt`
  (**proved over `hrow`, `hlim`**).

`Box210NullEveryStatement` is not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.SmoothFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped NNReal ENNReal Manifold

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **Row entropies converge, under the null condition of `L`** (`box211_rowNash_tendsto` with
`NoncollapsedRFLimitNullAt L` for `Box210NullEveryStatement`). -/
theorem box211_rowNash_tendsto_of_nullAt (hrow : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement) {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (hnL : NoncollapsedRFLimitNullAt L)
    (X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
    (hconv : L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅)
    {σ : ℝ} (hσ : 0 < σ) (hb : ((X none).time : ℝ) - σ ∈ L.limit.times) :
    (∀ᶠ j in atTop, ((X (some j)).time : ℝ) - σ ∈ limitTimes (L.toSmoothSeq.T j)) ∧
      Tendsto (fun j => pointedNashEntropy (L.g j) (L.K j) (((X (some j)).time : ℝ) - σ)
        (X (some j)).time (X (some j)).point.val) atTop
        (𝓝 (L.nash (X none).time (X none).point σ)) := by
  have hS := box210Setting L
  have hIn := L.pairFamily_nontrivial
  have hTt : Tendsto (fun j => ((X (some j)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hlimk := hlim L hS hIn (fun o => (X o).time) (fun o => (X o).point) hconv _ hσ hb
    (hnL hS hIn (X none).time (X none).point _ hb (sub_lt_self _ hσ))
  have hev := eventually_sub_sq_mem_times hS X hb hTt hσ.le
  refine ⟨hev.mono fun j hj => (L.pairs (some j)).subset hj.1, hlimk.congr' ?_⟩
  filter_upwards [hev] with j hj
  exact hrow L j (X (some j)) _ hσ hj.1 hj.2

/-- **`𝒩 ≤ 0` on a limit with its null condition.** Source: l.622 with Bamler I's `𝒩 ≤ 0`.
For every point `x` at a limit time `t` and `τ > 0`, `𝒩_x(τ) ≤ 0`, given only
`NoncollapsedRFLimitNullAt L`. (Proved below, `box216NashNonposOfNullAt`.) -/
def Box216NashNonposOfNullAtStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    NoncollapsedRFLimitNullAt L → ∀ (t : L.limit.times) (x : L.flow.Slice t) (τ : ℝ),
      0 < τ → L.nash t x τ ≤ 0

/-- **`𝒩 ≤ 0` from the null condition of `L`**: the proof of
`NoncollapsedRFLimit.nash_nonpos_of_children` with the null condition read at `L`. -/
theorem box216NashNonposOfNullAt (hrow : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement) : Box216NashNonposOfNullAtStatement := by
  intro n _ Y₀ τ₀ Tinf L hnL t x τ hτ
  by_cases hb : (t : ℝ) - τ ∈ L.limit.times
  swap
  · exact (limitPointedNash_of_not_mem _ _ _ hb).le
  have hS := box210Setting L
  have key : ∀ z : L.flow.SpaceTime, ∀ hbz : (z.time : ℝ) - τ ∈ L.limit.times,
      L.nash z.time z.point τ ≤ 0 := by
    intro z hbz
    obtain ⟨X, rfl, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
      (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
      (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated z
    obtain ⟨hev, hlimk⟩ := box211_rowNash_tendsto_of_nullAt hrow hlim L hnL X hconv hτ hbz
    refine le_of_tendsto hlimk ?_
    filter_upwards [hev] with k hk
    exact L.row_pointedNashEntropy_nonpos k hk
      ((L.pairs (some k)).subset (X (some k)).time.2) (sub_lt_self _ hτ) _
  exact key ⟨t, x⟩ hb

/-- **The limit Nash comparison of Bamler I, Thm 5.9, on a limit with its null condition**
(`Box216NashLimitComparisonStatement` for one `L`, given `NoncollapsedRFLimitNullAt L`).
(Proved below, `box216NashLimitComparisonOfNullAt`.) -/
def Box216NashLimitComparisonOfNullAtStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    NoncollapsedRFLimitNullAt L →
    ∀ (t r : L.limit.times) (hrt : r < t) (τ : ℝ), (t : ℝ) - τ ∈ L.limit.times →
    (t : ℝ) - τ < r → ∃ c : ℝ, 0 ≤ c ∧ ∀ x₁ x₂ : L.flow.Slice t,
      L.nash t x₁ τ - L.nash t x₂ τ ≤
        c * (ProbabilityMeasure.wassersteinOne (L.flow.kernelProbability r t hrt.le x₁)
          (L.flow.kernelProbability r t hrt.le x₂)).toReal +
        (n : ℝ) / 2 * Real.log (τ / ((r : ℝ) - ((t : ℝ) - τ)))

/-- **The limit Nash comparison from the null condition of `L`**: the proof of
`box216NashLimitComparison_of_children`, with the row entropies converging by
`box211_rowNash_tendsto_of_nullAt`. -/
theorem box216NashLimitComparisonOfNullAt_of_children (hrowN : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement) (hrow : Box216RowKernelWassersteinStatement)
    (hW : Box216KernelWassersteinLiminfStatement) :
    Box216NashLimitComparisonOfNullAtStatement := by
  intro n _ Y₀ τ₀ Tinf L hnL t r hrt τ hs hsr
  have hrt' : (r : ℝ) < t := hrt
  have hτ : 0 < τ := by linarith
  set s : ℝ := (t : ℝ) - τ with hsdef
  have hs' : s ∈ limitTimes Tinf := by rw [← L.times_eq]; exact hs
  obtain ⟨R, -, hsR, hRT⟩ := ENNReal.lt_iff_exists_real_btwn.mp hs'.2
  have hsR' : -s < R := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith [hs'.1])).1 hsR
  set m : ℝ := (s + r) / 2 with hmdef
  have hmr : m < r := by linarith
  have hsm : s < m := by linarith
  set Rmin : ℝ := -((n : ℝ) / (2 * (s + R))) with hRmin
  set c : ℝ := Real.sqrt ((n : ℝ) / (2 * (m - s)) - Rmin) with hcdef
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  refine ⟨c, hc0, fun x₁ x₂ => ?_⟩
  -- row approximants at the common time `t`
  have hS := box210Setting L
  obtain ⟨X₁, hX₁, hc₁, ht₁⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated
    (show (pairFamily L.toSmoothSeq Tinf L.limit none).flow.SpaceTime from ⟨t, x₁⟩)
  obtain ⟨X₂, hX₂, hc₂, ht₂⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated
    (show (pairFamily L.toSmoothSeq Tinf L.limit none).flow.SpaceTime from ⟨t, x₂⟩)
  -- entropies converge (box #3)
  have hb₁ : ((X₁ none).time : ℝ) - τ ∈ L.limit.times := by rw [hX₁]; exact hs
  have hb₂ : ((X₂ none).time : ℝ) - τ ∈ L.limit.times := by rw [hX₂]; exact hs
  obtain ⟨-, hN₁⟩ := box211_rowNash_tendsto_of_nullAt hrowN hlim L hnL X₁ hc₁ hτ hb₁
  obtain ⟨-, hN₂⟩ := box211_rowNash_tendsto_of_nullAt hrowN hlim L hnL X₂ hc₂ hτ hb₂
  rw [hX₁] at hN₁
  rw [hX₂] at hN₂
  have hN := hN₁.sub hN₂
  -- the limit kernel distance at `r` is finite
  have hfin : ProbabilityMeasure.wassersteinOne (L.flow.kernelProbability r t hrt.le x₁)
      (L.flow.kernelProbability r t hrt.le x₂) ≠ ⊤ :=
    ne_top_of_le_ne_top (edist_ne_top x₁ x₂)
      (wassersteinOne_kernel_le_edist L.flow r t hrt.le x₁ x₂)
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  -- choose `r' ∈ (m, r)` with a small log loss, avoiding the exceptional sets
  have hlog : Tendsto (fun r' : ℝ => (n : ℝ) / 2 * Real.log (τ / (r' - s))) (𝓝[<] (r : ℝ))
      (𝓝 ((n : ℝ) / 2 * Real.log (τ / ((r : ℝ) - s)))) := by
    have hcont : ContinuousAt (fun r' : ℝ => (n : ℝ) / 2 * Real.log (τ / (r' - s))) r := by
      have h1 : (r : ℝ) - s ≠ 0 := by linarith
      have h2 : τ / ((r : ℝ) - s) ≠ 0 := div_ne_zero hτ.ne' h1
      fun_prop (disch := assumption)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ r' in 𝓝[<] (r : ℝ), m < r' :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hmr) fun r' hr' => hr'.1
  have h2 := hlog.eventually (gt_mem_nhds (lt_add_of_pos_right
    ((n : ℝ) / 2 * Real.log (τ / ((r : ℝ) - s))) (half_pos hδ)))
  obtain ⟨l, hl, hlsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (h1.and h2)
  have hpos : volume (Ioo l (r : ℝ)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hl)).ne'
  have : (ae (volume.restrict (Ioo l (r : ℝ)))).NeBot :=
    ae_neBot.2 fun h => hpos (Measure.restrict_eq_zero.1 h)
  have hae := hW L t x₁ x₂ X₁ X₂ hX₁ hX₂ hc₁ hc₂
  obtain ⟨r', hr'I, hr'P⟩ :=
    ((ae_restrict_mem (measurableSet_Ioo (a := l) (b := (r : ℝ)))).and
      (ae_restrict_of_ae hae)).exists
  obtain ⟨hmr', hlog'⟩ := hlsub hr'I
  have hr'r : r' < r := hr'I.2
  have hr'mem : r' ∈ L.limit.times := L.ordConnected.out hs r.2 ⟨by linarith, hr'r.le⟩
  have hr't : r' < (t : ℝ) := hr'r.trans hrt'
  set ε : ℝ := δ / (2 * (c + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hP := hr'P hr'mem hr't ε hε
  have hrr : (⟨r', hr'mem⟩ : L.limit.times) ≤ r := hr'r.le
  have hmono := ENNReal.toReal_mono hfin (box216_wassersteinOne_kernel_mono L.flow hrr hrt.le x₁ x₂)
  -- the frequent row bound
  have hfreq : ∃ᶠ j in atTop,
      pointedNashEntropy (L.g j) (L.K j) (((X₁ (some j)).time : ℝ) - τ) (X₁ (some j)).time
          (X₁ (some j)).point.val -
        pointedNashEntropy (L.g j) (L.K j) (((X₂ (some j)).time : ℝ) - τ) (X₂ (some j)).time
          (X₂ (some j)).point.val ≤
      c * ((ProbabilityMeasure.wassersteinOne (L.flow.kernelProbability r t hrt.le x₁)
        (L.flow.kernelProbability r t hrt.le x₂)).toReal + ε) +
        (n : ℝ) / 2 * Real.log (τ / (r' - s)) := by
    have hRj : ∀ᶠ j in atTop, ENNReal.ofReal R < L.toSmoothSeq.T j :=
      L.T_tendsto.eventually (lt_mem_nhds hRT)
    refine (hP.and_eventually ((ht₁.and ht₂).and hRj)).mono ?_
    rintro j ⟨⟨hri, hj₁, hj₂, hWj⟩, ⟨hjt₁, hjt₂⟩, hjR⟩
    have hjt₁' : ((X₁ (some j)).time : ℝ) = t := hjt₁
    have hjt₂' : ((X₂ (some j)).time : ℝ) = t := hjt₂
    have hsj : s ∈ limitTimes (L.toSmoothSeq.T j) :=
      ⟨by linarith [hs'.1], (ENNReal.ofReal_le_ofReal hsR'.le).trans_lt hjR⟩
    have hR : ∀ y, Rmin ≤ metricScalarAt (L.g j s) y := fun y =>
      box216_row_scalar_ge L j hjR ⟨by linarith, hs'.1⟩ y
    have hcmp := pointedNashEntropy_comparison_all_dimensions_on
      (L.toSmoothSeq.isRicciFlowOn j) (L.toSmoothSeq.isKernel j) (limitTimes_ordConnected _)
      hsj hri (X₁ (some j)).time.2 (X₂ (some j)).time.2 (by linarith) hj₁.le hj₂.le Rmin hR
      (X₁ (some j)).point.val (X₂ (some j)).point.val
    have hid := hrow L j ⟨r', hri⟩ (X₁ (some j)).time (X₂ (some j)).time hj₁ hj₂
      (X₁ (some j)).point (X₂ (some j)).point
    rw [finrank_euclideanSpace_fin] at hcmp
    have e₁ : ((X₁ (some j)).time : ℝ) - τ = s := by rw [hjt₁']
    have e₂ : ((X₂ (some j)).time : ℝ) - τ = s := by rw [hjt₂']
    have hlogeq : Real.log ((((X₂ (some j)).time : ℝ) - s) / (r' - s)) =
        Real.log (τ / (r' - s)) := by
      rw [hjt₂', hsdef, sub_sub_cancel]
    rw [hlogeq] at hcmp
    rw [e₁, e₂]
    have hcr : Real.sqrt ((n : ℝ) / (2 * (r' - s)) - Rmin) ≤ c := by
      refine Real.sqrt_le_sqrt (sub_le_sub_right ?_ _)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by linarith) (by linarith)
    have hWs := (congrArg ENNReal.toReal hid).symm.trans_le hWj
    have hWr' : (ProbabilityMeasure.wassersteinOne
        (L.flow.kernelProbability ⟨r', hr'mem⟩ t
          (show (⟨r', hr'mem⟩ : L.limit.times) ≤ t from hr't.le) x₁)
        (L.flow.kernelProbability ⟨r', hr'mem⟩ t
          (show (⟨r', hr'mem⟩ : L.limit.times) ≤ t from hr't.le) x₂)).toReal ≤
        (ProbabilityMeasure.wassersteinOne (L.flow.kernelProbability r t hrt.le x₁)
          (L.flow.kernelProbability r t hrt.le x₂)).toReal := hmono
    have hWle := hWs.trans (add_le_add hWr' le_rfl)
    have hprod := mul_le_mul hcr hWle ENNReal.toReal_nonneg hc0
    exact hcmp.trans (add_le_add hprod le_rfl)
  have hle : L.nash t x₁ τ - L.nash t x₂ τ ≤
      c * ((ProbabilityMeasure.wassersteinOne (L.flow.kernelProbability r t hrt.le x₁)
        (L.flow.kernelProbability r t hrt.le x₂)).toReal + ε) +
        (n : ℝ) / 2 * Real.log (τ / (r' - s)) := by
    by_contra hcon
    obtain ⟨j, hj1, hj2⟩ :=
      (hfreq.and_eventually (hN.eventually (lt_mem_nhds (not_le.1 hcon)))).exists
    linarith
  have hcε : c * ε < δ / 2 := by
    rw [hεdef, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith [hle, hcε, hlog']

/-- **The limit Nash comparison from the null condition of `L`**, over `hrow`, `hlim`. -/
theorem box216NashLimitComparisonOfNullAt (hrow : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement) :
    Box216NashLimitComparisonOfNullAtStatement :=
  box216NashLimitComparisonOfNullAt_of_children hrow hlim box216RowKernelWasserstein
    box216KernelWassersteinLiminf

/-- **`x ↦ 𝒩_x(τ)` is continuous on a slice of a limit with its null condition**
(`Box216NashSliceContinuityStatement` for one `L`, with `NoncollapsedRFLimitNullAt L` in place
of `Ric = 0`, which is not used). (Proved below, `box216NashSliceContinuityOfNullAt`.) -/
def Box216NashSliceContinuityOfNullAtStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    NoncollapsedRFLimitNullAt L → ∀ (t : L.limit.times) (τ : ℝ), 0 < τ →
      (t : ℝ) - τ ∈ L.limit.times → Continuous fun x : L.flow.Slice t => L.nash t x τ

/-- **Continuity from the per-limit comparison**: the proof of
`box216NashSliceContinuity_of_comparison` at one `L`. -/
theorem box216NashSliceContinuityOfNullAt_of_comparison
    (hcmp : Box216NashLimitComparisonOfNullAtStatement) :
    Box216NashSliceContinuityOfNullAtStatement := by
  intro n _ Y₀ τ₀ Tinf L hnL t τ hτ hs
  rw [Metric.continuous_iff]
  intro b ε hε
  -- choose `r ∈ (t - τ, t)` with a small log term
  have hlog : Tendsto (fun r : ℝ => (n : ℝ) / 2 * Real.log (τ / (r - ((t : ℝ) - τ))))
      (𝓝[<] (t : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => (n : ℝ) / 2 * Real.log (τ / (r - ((t : ℝ) - τ))))
        (t : ℝ) := by
      have : (t : ℝ) - ((t : ℝ) - τ) ≠ 0 := by rw [sub_sub_cancel]; exact hτ.ne'
      have h2 : τ / ((t : ℝ) - ((t : ℝ) - τ)) ≠ 0 := by
        rw [sub_sub_cancel, div_self hτ.ne']
        exact one_ne_zero
      fun_prop (disch := assumption)
    have h0 : (n : ℝ) / 2 * Real.log (τ / ((t : ℝ) - ((t : ℝ) - τ))) = 0 := by
      rw [sub_sub_cancel, div_self hτ.ne', Real.log_one, mul_zero]
    rw [← h0]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (t : ℝ), (t : ℝ) - τ < r ∧
      (n : ℝ) / 2 * Real.log (τ / (r - ((t : ℝ) - τ))) < ε / 2 := by
    have h1 : ∀ᶠ r : ℝ in 𝓝[<] (t : ℝ), (t : ℝ) - τ < r :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith : (t : ℝ) - τ < t)) fun r hr => hr.1
    exact h1.and (hlog.eventually_lt_const (by linarith))
  obtain ⟨r, ⟨hsr, hrε⟩, hrt⟩ := (hev.and self_mem_nhdsWithin).exists
  have hr : r ∈ L.limit.times := L.ordConnected.out hs t.2 ⟨hsr.le, le_of_lt hrt⟩
  have hrt' : (⟨r, hr⟩ : L.limit.times) < t := hrt
  obtain ⟨c, hc0, hc⟩ := hcmp L hnL t ⟨r, hr⟩ hrt' τ hs hsr
  have hW : ∀ x y : L.flow.Slice t, (ProbabilityMeasure.wassersteinOne
      (L.flow.kernelProbability ⟨r, hr⟩ t hrt'.le x)
      (L.flow.kernelProbability ⟨r, hr⟩ t hrt'.le y)).toReal ≤ dist x y := fun x y => by
    have h := wassersteinOne_kernel_le_edist L.flow ⟨r, hr⟩ t hrt'.le x y
    rw [edist_dist] at h
    exact ENNReal.toReal_le_of_le_ofReal dist_nonneg h
  refine ⟨ε / (2 * (c + 1)), by positivity, fun a hab => ?_⟩
  have hcδ : c * dist a b ≤ ε / 2 := by
    calc c * dist a b ≤ c * (ε / (2 * (c + 1))) := mul_le_mul_of_nonneg_left hab.le hc0
      _ ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have h1 := hc a b
  have h2 := hc b a
  have hab' := hW a b
  have hba := hW b a
  rw [dist_comm b a] at hba
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hab' hc0]
  · nlinarith [mul_le_mul_of_nonneg_left hba hc0]

/-- **`x ↦ 𝒩_x(τ)` is continuous on a slice of a limit with its null condition**, over `hrow`,
`hlim`. -/
theorem box216NashSliceContinuityOfNullAt (hrow : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement) : Box216NashSliceContinuityOfNullAtStatement :=
  box216NashSliceContinuityOfNullAt_of_comparison (box216NashLimitComparisonOfNullAt hrow hlim)

end RicciFlow.Bamler.Structure
