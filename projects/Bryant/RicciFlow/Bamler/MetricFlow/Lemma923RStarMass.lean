/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923RStarModulus
import RicciFlow.Bamler.MetricFlow.Lemma923MapKernel
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity
import RicciFlow.Bamler.MetricFlow.PairCenterBallMass

/-!
# From the density bound to a uniform stage mass

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Lemma 9.23, the `r_*(α)` clause (arXiv v2 `synthflow31-arxiv-2.tex`, l.5465–5476), and
Claim 9.23.2 (`Cl_inf_vp_positive`, l.5540–5592). The `r_*(α)` lane, checkpoint RS-C (gap M9 of
the project notes).

UC3's forward-mass engine `Realization.exists_pos_density_limit_forward_of_stage` takes a mass
input `hS4`: at good times `w` slightly before `t(x_∞)`, eventually the stage conjugate heat
measures give the balls `B(x_k(w), ρ)` about the stage points of the centre at least a mass `m`.
For the `r_*(α)` clause, `m` must depend only on the constants fixed by `α`, not on `X^∞`. This
file derives `hS4` with the named mass

  `stageMassConstOf n r αv a c₁ = a/8 · ballVolumeConstant n (r/2) αv c₁`

from the density bound `v^k(x_k) ≥ a` at the points, the bounds of Definition 9.20 at `(r, αv)`
of the chart flows, and a density modulus `c₁` (`ChartFlow.DensityModulus`, the interface of
RS-B's Lemma U) as a hypothesis.

## Main results

- `MetricFlowPair.inv_four_mul_measure_ball_le_of_wassersteinOnePrimal_le`: the reproduction
  step with explicit constants. If `d_{W₁}(δ_z, ν_{x;s}) ≤ ρ/4`, then
  `μ_s(B(z, ρ)) ≥ ¼ μ_T(B(x, ρ/2))`.
- `MetricFlowPair.inv_four_mul_measure_ball_le_of_isHCenter`: its form at `H`-centres, for
  `T - s ≤ ρ²/(16 (H + 1))`. This is the explicit version of the existential
  `MetricFlowPair.exists_measure_ball_ge_of_isHCenter`.
- `Lemma923Map.stageMassConstOf`, `stageMassConstOf_pos`: the named mass.
- `Lemma923Map.nonterminalDensity_toSpaceTime_eq_chartFlowDensity` (risk R3 of the plan): at the
  chart point, the density `nonterminalDensity` of the pair's conjugate flow is the chart
  density `chartFlowDensity` at the stage `0` and the centre of the base ball.
- `Lemma923Map.ofReal_le_measure_ball_of_densityModulus`: one stage at the time of its point.
  `v(x_i) ≥ a` gives `μ_{t_i}(B(x_i, c₁)) ≥ a/2 · ballVolumeConstant n (r/2) αv c₁`.
- `Lemma923Map.Realization.stageMass_of_densityModulus` (**the core of RS-C**): the input `hS4`
  of UC3 with the mass `stageMassConstOf n r αv a c₁` and any radius `ρ ≥ 2 c₁`.

## The argument

Let `k` be a large stage, `x_k = x_{idx k}` its point at the time `t_k`, and `w < t(x_∞)` with
`t(x_∞) - w` small.

1. **Density identification.** At the chart point, `nonterminalDensity` and the chart density
   of the conjugate flow restricted to the chart window are continuous densities of the same
   measure. So they agree (`RegularChart.density_eq_of_slice_eq_of_sigmaCompact`), and
   `chartFlowDensity(0, centre) ≥ a`.
2. **Lemma U** (`hU`) gives `chartFlowDensity(0, ·) ≥ a/2` on the ball of radius `c₁` of the
   base ball. A chart ball of radius `c₁ < r/2` lies in the base ball, and its points are within
   `c₁` in the restricted metric.
3. **Bishop–Gromov** (`ChartRealization.le_volume_ball_of_isCompact_closure` at `R = r/2`):
   `|B_{g(t_k)}(y_k, c₁)| ≥ ballVolumeConstant n (r/2) αv c₁`.
4. **Chart to stage measure.** The chart identity of FB-8 gives
   `μ_{t_k}(ψ_{t_k}(B(y_k, c₁))) = ∫_{B(y_k, c₁)} v dg`, and the slice map is `1`-Lipschitz
   (`RegularChart.edist_slice_le_riemannianEDistOf`). So
   `μ_{t_k}(B(x_k, c₁)) ≥ a/2 · ballVolumeConstant n (r/2) αv c₁`.
5. **Reproduction.** Proposition 9.16(a) at the chart centre (CP-3,
   `Realization.exists_wassersteinOnePrimal_dirac_kernel_le`) gives
   `d_{W₁}(δ_{x_k(w)}, ν_{x_k; w}) ≤ C √(t_k - w) ≤ ρ/4`. The explicit reproduction step then
   gives `μ_w(B(x_k(w), ρ)) ≥ ¼ μ_{t_k}(B(x_k, ρ/2))`, and `c₁ ≤ ρ/2`.

Only the time `δ` depends on the realization, through the constant `C` of CP-3. The mass
depends on `(n, r, αv, a, c₁)` alone.

## Relation to the proof of Claim 9.23.2 (proof repair M9)

The paper bounds the mass near `x_i(t*)` below by `½ μ^∞_{t(x_∞)}(B(x_∞, r_*/8))` (l.5550–5589),
a quantity of `X^∞` that `α` does not control, and uses `α` only in its last step, "by standard
parabolic derivative estimates" (l.5590). Here the mass comes from the stages: the density bound
at `x_k`, Lemma U and Bishop–Gromov give a mass fixed by `(n, r, αv, a, c₁)`, and the reproduction
step at the stage carries it back to the time `w`. Neither an `H`-centre of `x_∞` nor the
convergence at `w` (Claim 9.23.1) is used: Proposition 9.16(a) at the chart centre of the stage
replaces both.

## Labels

`stageMassConstOf` is **D**. Every theorem is **P**. No K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

/-! ### The reproduction step with explicit constants -/

namespace Bamler.MetricFlowPair

open MetricFlow MeasureTheory.ProbabilityMeasure Metric

variable {I : Set ℝ}

/-- Every point of `B(x, ρ/2)` sends mass at least `¼` into `B(z, ρ)` once
`d_{W₁}(δ_z, ν_{x;s}) ≤ ρ/4`. -/
private theorem inv_four_le_kernel_ball_of_wassersteinOnePrimal_le (P : MetricFlowPair.{u} I)
    {s T : P.times} (hsT : s ≤ T) {x : P.flow.Slice T} {z : P.flow.Slice s} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hz : wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
      (P.flow.kernelProbability s T hsT x) ≤ ENNReal.ofReal (ρ / 4))
    {y : P.flow.Slice T} (hy : y ∈ ball x (ρ / 2)) : 4⁻¹ ≤ P.flow.kernel s T hsT y (ball z ρ) := by
  set ν : Measure (P.flow.Slice s) := P.flow.kernel s T hsT y
  have hB : MeasurableSet (ball z ρ) := isOpen_ball.measurableSet
  have h2 := P.flow.wassersteinOnePrimal_kernel_le_edist s T hsT x y
  have h3 := wassersteinOnePrimal_triangle (Measure.dirac z).toProbabilityMeasure
    (P.flow.kernelProbability s T hsT x) (P.flow.kernelProbability s T hsT y)
  rw [wassersteinOnePrimal_dirac] at h3
  have hW : ∫⁻ w, edist z w ∂ν ≤ ENNReal.ofReal (3 * ρ / 4) := by
    have hy' : edist x y ≤ ENNReal.ofReal (ρ / 2) := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by rw [dist_comm]; exact (mem_ball.1 hy).le)
    calc ∫⁻ w, edist z w ∂ν = ∫⁻ w, edist z w ∂(P.flow.kernelProbability s T hsT y :
          Measure (P.flow.Slice s)) := rfl
      _ ≤ _ := h3
      _ ≤ ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 2) := add_le_add hz (h2.trans hy')
      _ = ENNReal.ofReal (3 * ρ / 4) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1
          ring
  have hM := mul_meas_ge_le_lintegral₀ (μ := ν) (measurable_edist_right (x := z)).aemeasurable
    (ENNReal.ofReal ρ)
  have hcompl : (ball z ρ)ᶜ ⊆ {w | ENNReal.ofReal ρ ≤ edist z w} := by
    intro w hw
    simp only [mem_compl_iff, mem_ball, not_lt] at hw
    simp only [Set.mem_ofPred_eq, edist_dist]
    exact ENNReal.ofReal_le_ofReal (by rwa [dist_comm])
  have hc : ν (ball z ρ)ᶜ ≤ ENNReal.ofReal (3 / 4) := by
    have h4 : ENNReal.ofReal ρ * ν (ball z ρ)ᶜ ≤ ENNReal.ofReal (3 * ρ / 4) :=
      (mul_le_mul_right (measure_mono hcompl) _).trans (hM.trans hW)
    rw [show 3 * ρ / 4 = ρ * (3 / 4) by ring, ENNReal.ofReal_mul hρ.le] at h4
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hρ).ne' ENNReal.ofReal_ne_top).1 h4
  have hsum : ν (ball z ρ) + ν (ball z ρ)ᶜ = 1 := by
    rw [measure_add_measure_compl hB, measure_univ]
  have h14 : (4⁻¹ : ℝ≥0∞) + ENNReal.ofReal (3 / 4) = 1 := by
    rw [show (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  calc (4⁻¹ : ℝ≥0∞) = 1 - ENNReal.ofReal (3 / 4) := by
        rw [← h14, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
    _ ≤ 1 - ν (ball z ρ)ᶜ := tsub_le_tsub_left hc 1
    _ = ν (ball z ρ) := by
        rw [← hsum, ENNReal.add_sub_cancel_right (measure_ne_top _ _)]

/-- **The reproduction step with explicit constants** (journal Claim 9.23.2, display
(`eq_muinfty_tstar12`), at an arbitrary point instead of an `H`-centre): for a metric flow pair,
times `s ≤ T`, points `x ∈ X_T` and `z ∈ X_s` with `d_{W₁}(δ_z, ν_{x;s}) ≤ ρ/4`,
`μ_s(B(z, ρ)) ≥ ¼ μ_T(B(x, ρ/2))`. Every `y ∈ B(x, ρ/2)` has first moment of `ν_{y;s}` about `z`
at most `3ρ/4` (the `W₁` triangle inequality and the `1`-Lipschitz bound
`d_{W₁}(ν_{x;s}, ν_{y;s}) ≤ d(x, y)`), so Markov's inequality gives `ν_{y;s}(B(z, ρ)) ≥ ¼`; the
reproduction formula `μ_s = ∫ ν_{y;s} dμ_T(y)` concludes. -/
theorem inv_four_mul_measure_ball_le_of_wassersteinOnePrimal_le (P : MetricFlowPair.{u} I)
    {s T : P.times} (hsT : s ≤ T) (x : P.flow.Slice T) (z : P.flow.Slice s) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hz : wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
      (P.flow.kernelProbability s T hsT x) ≤ ENNReal.ofReal (ρ / 4)) :
    4⁻¹ * (P.conjugate.probability T : Measure (P.flow.Slice T)) (ball x (ρ / 2)) ≤
      (P.conjugate.probability s : Measure (P.flow.Slice s)) (ball z ρ) := by
  set μT : Measure (P.flow.Slice T) := (P.conjugate.probability T : Measure (P.flow.Slice T))
  have hB : MeasurableSet (ball z ρ) := isOpen_ball.measurableSet
  calc 4⁻¹ * μT (ball x (ρ / 2))
      = ∫⁻ _ in ball x (ρ / 2), 4⁻¹ ∂μT := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in ball x (ρ / 2), P.flow.kernel s T hsT y (ball z ρ) ∂μT :=
        setLIntegral_mono ((P.flow.kernel s T hsT).measurable_coe hB)
          fun y hy => inv_four_le_kernel_ball_of_wassersteinOnePrimal_le P hsT hρ hz hy
    _ ≤ ∫⁻ y, P.flow.kernel s T hsT y (ball z ρ) ∂μT := setLIntegral_le_lintegral _ _
    _ = (P.conjugate.probability s : Measure (P.flow.Slice s)) (ball z ρ) := by
        rw [P.conjugate.reproduction s T hsT,
          Measure.bind_apply hB (P.flow.kernel s T hsT).measurable.aemeasurable]

/-- **Ball mass about `H`-centres with explicit constants** (the explicit form of
`MetricFlowPair.exists_measure_ball_ge_of_isHCenter`): for times `s ≤ T` with
`T - s ≤ ρ²/(16 (H + 1))` and an `H`-centre `z` of `x ∈ X_T` at `s`,
`μ_s(B(z, ρ)) ≥ ¼ μ_T(B(x, ρ/2))`. The centre bound `d_{W₁}(δ_z, ν_{x;s}) ≤ √(H (T - s)) ≤ ρ/4`
feeds `inv_four_mul_measure_ball_le_of_wassersteinOnePrimal_le`. -/
theorem inv_four_mul_measure_ball_le_of_isHCenter (P : MetricFlowPair.{u} I) (H : ℝ≥0)
    {s T : P.times} (hsT : s ≤ T) {x : P.flow.Slice T} {z : P.flow.Slice s}
    (hz : P.flow.IsHCenter H s T hsT x z) {ρ : ℝ} (hρ : 0 < ρ)
    (hδ : (T : ℝ) - s ≤ ρ ^ 2 / (16 * ((H : ℝ) + 1))) :
    4⁻¹ * (P.conjugate.probability T : Measure (P.flow.Slice T)) (ball x (ρ / 2)) ≤
      (P.conjugate.probability s : Measure (P.flow.Slice s)) (ball z ρ) := by
  have hH : (0 : ℝ) ≤ H := H.2
  have hsqrt : Real.sqrt ((H : ℝ) * ((T : ℝ) - s)) ≤ ρ / 4 := by
    have hΔ : 0 ≤ (T : ℝ) - s := sub_nonneg.2 hsT
    rw [Real.sqrt_le_left (by linarith)]
    have h1 : (H : ℝ) * ((T : ℝ) - s) ≤ ((H : ℝ) + 1) * ((T : ℝ) - s) :=
      mul_le_mul_of_nonneg_right (by linarith) hΔ
    have h2 : ((H : ℝ) + 1) * ((T : ℝ) - s) ≤ ((H : ℝ) + 1) * (ρ ^ 2 / (16 * ((H : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hδ (by linarith)
    have h3 : ((H : ℝ) + 1) * (ρ ^ 2 / (16 * ((H : ℝ) + 1))) = (ρ / 4) ^ 2 := by
      field_simp
      ring
    linarith
  exact P.inv_four_mul_measure_ball_le_of_wassersteinOnePrimal_le hsT x z hρ
    ((P.flow.wassersteinOnePrimal_le_of_isHCenter s T hsT hz).trans
      (ENNReal.ofReal_le_ofReal hsqrt))

end Bamler.MetricFlowPair

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

/-! ### The named mass -/

/-- **The uniform stage mass of RS-C**, a named function of `(n, r, αv, a, c₁)`:
`a/8 · ballVolumeConstant n (r/2) αv c₁`. It is a quarter (the reproduction step) of `a/2` (the
density modulus) times the Bishop–Gromov floor of the volume of a ball of radius `c₁` under the
bounds of Definition 9.20 at `(r, αv)`. -/
def stageMassConstOf (n : ℕ) (r αv a c₁ : ℝ) : ℝ :=
  a / 8 * ChartRealization.ballVolumeConstant n (r / 2) αv c₁

/-- The stage mass is positive. -/
theorem stageMassConstOf_pos (n : ℕ) {r αv a c₁ : ℝ} (hr : 0 < r) (hαv : 0 < αv) (ha : 0 < a)
    (hc₁ : 0 < c₁) : 0 < stageMassConstOf n r αv a c₁ := by
  have := ChartRealization.ballVolumeConstant_pos n (half_pos hr) hαv hc₁
  unfold stageMassConstOf
  positivity

/-! ### One stage at the time of its point -/

section Stage

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}

/-- **The density identification at the chart point** (risk R3 of the plan): if the chart window
`[t_i - r², t_i + r²]` lies in the open times of `ψ i`, then at the chart point
`ψ_i(y_i, t_i)` the density `nonterminalDensity` of the conjugate flow of `X^{φ₀ i}` is the chart
density `chartFlowDensity … i` at the stage `0` and the centre of the base ball. Both are
continuous chart densities at `t_i` of the same measure (`t_i` is not terminal, since
`t_i + r²` is a later time), so they agree (`RegularChart.density_eq_of_slice_eq_of_sigmaCompact`).
-/
theorem nonterminalDensity_toSpaceTime_eq_chartFlowDensity {n : ℕ} {r : ℝ} (hr : 0 < r)
    {φ₀ : ℕ → ℕ} (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
    (yk : ∀ k, (ψ k).Carrier) (tk : ℕ → ℝ)
    (hwk : ∀ k, Icc (tk k - r ^ 2) (tk k + r ^ 2) ⊆ (ψ k).openTimes) (i : ℕ)
    (hIi : (P (some (φ₀ i))).times.OrdConnected) (h : tk i ∈ (ψ i).times) :
    nonterminalDensity hIi (P (some (φ₀ i))).conjugate ((ψ i).toSpaceTime (yk i, ⟨tk i, h⟩)) =
      chartFlowDensity ψ hn yk tk hwk i 0
        (baseBallCenter (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
          (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
          (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point hr) := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hst : tk i ∈ Ioo (tk i - r ^ 2) (tk i + r ^ 2) := ⟨by linarith, by linarith⟩
  have hto : tk i ∈ (ψ i).openTimes := hwk i (Ioo_subset_Icc_self hst)
  have hup : tk i + r ^ 2 ∈ (ψ i).openTimes := hwk i ⟨by linarith, le_rfl⟩
  have hnm : ¬ IsGreatest (P (some (φ₀ i))).times (tk i) := fun hg =>
    absurd (hg.2 ((ψ i).times_subset hup.1)) (by linarith)
  have hJI := Ioo_subset_times_of_window tk hwk i
  have hmid : tk i + r ^ 2 / 2 ∈ Ioo (tk i - r ^ 2) (tk i + r ^ 2) :=
    ⟨by linarith, by linarith⟩
  have hlater : ∃ r', r' ∈ Ioo (tk i - r ^ 2) (tk i + r ^ 2) ∧ r' ∈ (ψ i).times ∧ tk i < r' :=
    ⟨_, hmid, (hwk i (Ioo_subset_Icc_self hmid)).1, by linarith⟩
  have hv := comap_eq_withDensity_nonterminalDensity hIi (P (some (φ₀ i))).conjugate (ψ i) hto hnm
  have hw := (ψ i).comap_eq_withDensity_chartConjugateDensity hJI ordConnected_Ioo
    ((P (some (φ₀ i))).conjugate.restrict (P (some (φ₀ i))).flow hJI) hst h hlater
  have hvc := continuous_nonterminalDensity hIi (P (some (φ₀ i))).conjugate (ψ i) hto hnm
  have hwc := (ψ i).continuous_chartConjugateDensity hJI ordConnected_Ioo
    ((P (some (φ₀ i))).conjugate.restrict (P (some (φ₀ i))).flow hJI) hst h hlater
  have hw0 := (ψ i).chartConjugateDensity_nonneg hJI ordConnected_Ioo
    ((P (some (φ₀ i))).conjugate.restrict (P (some (φ₀ i))).flow hJI) hst h hlater
  have key := Bamler.MetricFlow.RegularChart.density_eq_of_slice_eq_of_sigmaCompact (ψ i) (ψ i)
    hto.1 h ((P (some (φ₀ i))).conjugate.probability ⟨tk i, (ψ i).times_subset hto.1⟩ :
      Measure _)
    hvc hwc (fun _ => nonterminalDensity_nonneg hIi _ _) hw0 hv hw (p := yk i) (q := yk i) rfl
  refine key.trans ?_
  have e := ChartFlow.ballFun_of_add_eq ((ψ i).toChartFlow (yk i) (tk i)) (hn i) r
    ((ψ i).chartConjugateDensity hJI ordConnected_Ioo
      ((P (some (φ₀ i))).conjugate.restrict (P (some (φ₀ i))).flow hJI)) (σ := 0)
    (zero_add (tk i))
    (baseBallCenter (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
      (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
      (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point hr)
  have e2 : ((ψ i).toChartFlow (yk i) (tk i)).uncast (hn i)
      (baseBallCenter (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
        (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
        (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point hr).val = yk i :=
    ChartFlow.uncast_point (hn i) ((ψ i).toChartFlow (yk i) (tk i))
  rw [e2] at e
  exact e.symm

/-- **One stage at the time of its point** (steps 1–4 of the module docstring). Let the chart
flows of `(ψ, yk, tk)` have the bounds of Definition 9.20 at `(r, αv)`, with chart windows in the
open times, let `c₁ ∈ (0, r/2)` be a density modulus for the threshold `a` (Lemma U's interface),
and let the chart point `ψ_i(y_i, t_i)` be `X` with `v(X) ≥ a`, `v` the density of the conjugate
flow of `X^{φ₀ i}`. Then `μ_{t(X)}(B(X, c₁)) ≥ a/2 · ballVolumeConstant n (r/2) αv c₁`. -/
theorem ofReal_le_measure_ball_of_densityModulus {n : ℕ} {r : ℝ} (hr : 0 < r) {φ₀ : ℕ → ℕ}
    (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
    (yk : ∀ k, (ψ k).Carrier) (tk : ℕ → ℝ) {αv : ℝ} (hαv : 0 < αv)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (tk k)).castDim (hn k)).Bounds r αv)
    (hwk : ∀ k, Icc (tk k - r ^ 2) (tk k + r ^ 2) ⊆ (ψ k).openTimes)
    {a c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁r : c₁ < r / 2)
    (hU : ChartFlow.DensityModulus.{u} n hr αv a c₁) (i : ℕ)
    {X : (P (some (φ₀ i))).flow.SpaceTime}
    (hX : ∃ h : tk i ∈ (ψ i).times, (ψ i).toSpaceTime (yk i, ⟨tk i, h⟩) = X)
    (hIi : (P (some (φ₀ i))).times.OrdConnected)
    (hdens : a ≤ nonterminalDensity hIi (P (some (φ₀ i))).conjugate X) :
    ENNReal.ofReal (a / 2 * ChartRealization.ballVolumeConstant n (r / 2) αv c₁) ≤
      ((P (some (φ₀ i))).conjugate.probability X.time : Measure _)
        (Metric.ball X.point c₁) := by
  obtain ⟨h, rfl⟩ := hX
  have := borelSpace_borelOf (ψ i).Carrier
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hst : tk i ∈ Ioo (tk i - r ^ 2) (tk i + r ^ 2) := ⟨by linarith, by linarith⟩
  have hJI := Ioo_subset_times_of_window tk hwk i
  have hmid : tk i + r ^ 2 / 2 ∈ Ioo (tk i - r ^ 2) (tk i + r ^ 2) :=
    ⟨by linarith, by linarith⟩
  have hlater : ∃ r', r' ∈ Ioo (tk i - r ^ 2) (tk i + r ^ 2) ∧ r' ∈ (ψ i).times ∧ tk i < r' :=
    ⟨_, hmid, (hwk i (Ioo_subset_Icc_self hmid)).1, by linarith⟩
  -- step 1: the density bound at the centre; step 2: Lemma U
  rw [nonterminalDensity_toSpaceTime_eq_chartFlowDensity hr ψ hn yk tk hwk i hIi h] at hdens
  obtain ⟨-, -, -, h1, h2, h3, h4⟩ := chartFlowDensity_spec hr ψ hn yk tk hb hwk
  have hlow := hU _ (hb i) _ (h1 i) (h2 i) (h3 i) (h4 i) hdens
  set S : Set (ψ i).Carrier := riemannianBallOf ((ψ i).metric (tk i)) (yk i) c₁ with hSdef
  have hfS : ∀ z ∈ S, a / 2 ≤ (ψ i).chartConjugateDensity hJI ordConnected_Ioo
      ((P (some (φ₀ i))).conjugate.restrict (P (some (φ₀ i))).flow hJI) (tk i) z := by
    intro z hz
    obtain ⟨z', rfl⟩ := ChartFlow.surjective_uncast (hn i) ((ψ i).toChartFlow (yk i) (tk i)) z
    have hd : riemannianEDistOf
        ((((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
          (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time)
        (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point z' < ENNReal.ofReal c₁ := by
      rw [ChartFlow.time_cast, ← ChartFlow.riemannianEDistOf_uncast, ChartFlow.uncast_point]
      exact hz
    have hball : riemannianBallOf
        ((((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
          (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time)
        (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point c₁ ⊆
        baseBall (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
          (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
          (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r :=
      riemannianBallOf_mono _ _ (by linarith)
    have hd' : riemannianEDistOf ((ballSolution
        (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
        (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
        (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r (r ^ 2)
        (pow_pos hr 2)).base.metric 0)
        (baseBallCenter (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
          (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
          (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point hr) ⟨z', hball hd⟩ <
        ENNReal.ofReal c₁ := by
      rw [ballSolution_metric_zero hr]
      exact Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset _ _ _
        ⟨z', hball hd⟩ hball hd
    exact (hlow ⟨z', hball hd⟩ hd').trans_eq
      (ChartFlow.ballFun_of_add_eq _ (hn i) r _ (zero_add (tk i)) ⟨z', hball hd⟩)
  -- step 3: Bishop–Gromov at `R = r/2`
  have hbc : ((ψ i).toChartFlow (yk i) (tk i)).Bounds r αv :=
    (ChartFlow.bounds_cast (hn i) _).1 (hb i)
  have hinv2 : (r ^ 2)⁻¹ ≤ ((r / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have hvol : ENNReal.ofReal (ChartRealization.ballVolumeConstant (ψ i).dim (r / 2) αv c₁) ≤
      riemannianVolumeMeasure (𝓡 (ψ i).dim) (ψ i).Carrier ((ψ i).metric (tk i)) S :=
    ChartRealization.le_volume_ball_of_isCompact_closure ((ψ i).metric (tk i)) (yk i)
      (half_pos hr) hαv hc₁ (by linarith)
      (fun _ _ => hbc.isCompact_closure.of_isClosed_subset isClosed_closure
        (closure_mono (riemannianBallOf_mono _ _ (by linarith))))
      (fun z hz => (hbc.curvature (tk i)
        ⟨show tk i - r ^ 2 ≤ tk i by linarith, show tk i ≤ tk i + r ^ 2 by linarith⟩ z
        (riemannianBallOf_mono _ _ (by linarith) hz)).trans hinv2) hbc.volume
  have hbvc : 0 < ChartRealization.ballVolumeConstant (ψ i).dim (r / 2) αv c₁ :=
    ChartRealization.ballVolumeConstant_pos _ (half_pos hr) hαv hc₁
  have hdim : ChartRealization.ballVolumeConstant (ψ i).dim (r / 2) αv c₁ =
      ChartRealization.ballVolumeConstant n (r / 2) αv c₁ := by
    rw [hn i]
  -- step 4: the chart identity and the `1`-Lipschitz slice map
  have hSm : MeasurableSet S := (isOpen_riemannianBallOf _ _ _).measurableSet
  have himg := (ψ i).measure_image_slice_of_sigmaCompact h
    ((ψ i).comap_eq_withDensity_chartConjugateDensity hJI ordConnected_Ioo
      ((P (some (φ₀ i))).conjugate.restrict (P (some (φ₀ i))).flow hJI) hst h hlater) hSm
  have hsub : (ψ i).slice ⟨tk i, h⟩ '' S ⊆ Metric.ball ((ψ i).slice ⟨tk i, h⟩ (yk i)) c₁ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_ball, dist_comm, ← edist_lt_ofReal]
    exact ((ψ i).edist_slice_le_riemannianEDistOf _ _ _).trans_lt hz
  calc ENNReal.ofReal (a / 2 * ChartRealization.ballVolumeConstant n (r / 2) αv c₁)
      = ENNReal.ofReal (a / 2) *
          ENNReal.ofReal (ChartRealization.ballVolumeConstant (ψ i).dim (r / 2) αv c₁) := by
        rw [← hdim, ENNReal.ofReal_mul' hbvc.le]
    _ ≤ ENNReal.ofReal (a / 2) *
          riemannianVolumeMeasure (𝓡 (ψ i).dim) (ψ i).Carrier ((ψ i).metric (tk i)) S := by
        gcongr
    _ = ∫⁻ _ in S, ENNReal.ofReal (a / 2)
          ∂riemannianVolumeMeasure (𝓡 (ψ i).dim) (ψ i).Carrier ((ψ i).metric (tk i)) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in S, ENNReal.ofReal ((ψ i).chartConjugateDensity hJI ordConnected_Ioo
            ((P (some (φ₀ i))).conjugate.restrict (P (some (φ₀ i))).flow hJI) (tk i) z)
          ∂riemannianVolumeMeasure (𝓡 (ψ i).dim) (ψ i).Carrier ((ψ i).metric (tk i)) :=
        setLIntegral_mono' hSm fun z hz => ENNReal.ofReal_le_ofReal (hfS z hz)
    _ = _ := himg.symm
    _ ≤ _ := measure_mono hsub

end Stage

/-! ### The stage mass input of UC3 -/

namespace Realization

section Chart

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {H : ℝ≥0} {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {r : ℝ} {hr : 0 < r} {r₁ R₁ : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hr r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- The chart point of the chart data at the base time is the point `x_{φ₀ (L.sub k)}`: the field
`base` of a chart realization, transported along its chart link (`IsChartRealization`). -/
private theorem IsChartRealization.exists_toSpaceTime_eq (hC : D.IsChartRealization ψ hn yk)
    (k : ℕ) :
    ∃ h : ((xs (φ₀ (L.sub k))).time : ℝ) ∈ (ψ (L.sub k)).times,
      (ψ (L.sub k)).toSpaceTime (yk (L.sub k), ⟨_, h⟩) = xs (φ₀ (L.sub k)) := by
  obtain ⟨h, hx⟩ := Eq.mp (congrArg
    (fun T : Σ m : ℕ, Σ φ : (P (some m)).flow.RegularChart, L.domain → φ.Carrier =>
      ∃ h : ((xs T.1).time : ℝ) ∈ T.2.1.times,
        T.2.1.toSpaceTime (T.2.2 ⟨L.center, L.center_mem⟩, ⟨_, h⟩) = xs T.1)
    (hC.chartTriple_eq k)) (D.base k)
  refine ⟨h, ?_⟩
  have hc : L.toChart k ⟨L.center, L.center_mem⟩ = yk (L.sub k) := L.toChart_center k
  exact (congrArg (fun y => (ψ (L.sub k)).toSpaceTime (y, ⟨_, h⟩)) hc).symm.trans hx

/-- **The stage mass input of UC3 from a density modulus** (the core of RS-C; the hypothesis
`hS4` of `Realization.exists_pos_density_limit_forward_of_stage`, with the named mass). Let `D`
be the chart realization of chart data `(φ₀, ψ, yk)` whose chart flows have the bounds of
Definition 9.20 at `(r, αv)`, with chart windows in the open times, and let the densities at the
points satisfy `v^k(x_k) ≥ a` eventually. Let `c₁ ∈ (0, r/2)` be a density modulus for the
threshold `a` (the interface of Lemma U, `ChartFlow.DensityModulus`) and `ρ ≥ 2 c₁`. Then for
every good time `w` slightly before `t(x_∞)`, eventually the stage conjugate heat measure at `w`
gives the ball of radius `ρ` about the stage point `x_k(w)` of the centre at least
`stageMassConstOf n r αv a c₁`. Only the time `δ` depends on `D` (through the constant of
Proposition 9.16(a) at the chart centre, CP-3); the mass is a function of `(n, r, αv, a, c₁)`. -/
theorem stageMass_of_densityModulus (hI : ∀ o, (P o).times.OrdConnected)
    (hC : D.IsChartRealization ψ hn yk) {αv : ℝ} (hαv : 0 < αv)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds r αv)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - r ^ 2) ((xs (φ₀ k)).time + r ^ 2) ⊆
      (ψ k).openTimes)
    {a : ℝ}
    (hdens : ∀ᶠ k in atTop, a ≤ nonterminalDensity (hI (some k)) (P (some k)).conjugate (xs k))
    {ρ c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁ρ : c₁ ≤ ρ / 2) (hc₁r : c₁ < r / 2)
    (hU : ChartFlow.DensityModulus.{u} n hr αv a c₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w (hg : D.IsGoodTime w), w < (xInf.time : ℝ) →
      (xInf.time : ℝ) - w < δ → ∀ᶠ k in atTop,
        ENNReal.ofReal (stageMassConstOf n r αv a c₁) ≤
          ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hg.1⟩ : Measure _)
            (Metric.ball (D.slice k hg.1 ⟨L.center, L.center_mem⟩) ρ) := by
  have hρ : 0 < ρ := by linarith
  obtain ⟨Ca, hCa, hW⟩ := D.exists_wassersteinOnePrimal_dirac_kernel_le
  refine ⟨ρ ^ 2 / (16 * Ca ^ 2), by positivity, fun w hg hwT hwδ => ?_⟩
  have hw := hg.1
  set T : ℝ := (xInf.time : ℝ) with hT
  -- the budget `Ca √(t(x_∞) - w) < ρ/4`
  have hA : Ca * Real.sqrt (T - w) < ρ / 4 := by
    have h1 : Real.sqrt (T - w) < ρ / (4 * Ca) := by
      rw [Real.sqrt_lt' (by positivity)]
      calc T - w < ρ ^ 2 / (16 * Ca ^ 2) := hwδ
        _ = (ρ / (4 * Ca)) ^ 2 := by ring
    calc Ca * Real.sqrt (T - w) < Ca * (ρ / (4 * Ca)) := mul_lt_mul_of_pos_left h1 hCa
      _ = ρ / 4 := by field_simp
  -- the times of the points converge to `t(x_∞)`
  have hTk : Tendsto (fun k => ((xs (D.idx k)).time : ℝ)) atTop (𝓝 T) :=
    D.tendsto_base_time.congr D.base_time
  have hsq : Tendsto (fun k => Ca * Real.sqrt (((xs (D.idx k)).time : ℝ) - w)) atTop
      (𝓝 (Ca * Real.sqrt (T - w))) :=
    ((hTk.sub_const w).sqrt).const_mul Ca
  filter_upwards [hsq.eventually (gt_mem_nhds hA),
    hTk.eventually (Ioo_mem_nhds D.time_mem.1 D.time_mem.2), hTk.eventually (lt_mem_nhds hwT),
    D.strictMono_idx.tendsto_atTop.eventually hdens] with k hk₁ hk₂ hk₃ hk₄
  -- steps 1–4 at the stage `idx k = φ₀ (L.sub k)`, at the time of its point
  have hmass : ENNReal.ofReal (a / 2 * ChartRealization.ballVolumeConstant n (r / 2) αv c₁) ≤
      ((P (some (D.idx k))).conjugate.probability (xs (D.idx k)).time : Measure _)
        (Metric.ball (xs (D.idx k)).point c₁) := by
    rw [hC.idx_eq k] at hk₄ ⊢
    exact ofReal_le_measure_ball_of_densityModulus hr ψ hn yk
      (fun k => ((xs (φ₀ k)).time : ℝ)) hαv hb hwk hc₁ hc₁r hU (L.sub k)
      (IsChartRealization.exists_toSpaceTime_eq hC k) (hI _) hk₄
  -- the stage point of the centre at the time of the point is the point (field `base`)
  have hbase : D.slice k hk₂ ⟨L.center, L.center_mem⟩ = (xs (D.idx k)).point := by
    have hb' : ∀ hh : ((xs (D.idx k)).time : ℝ) ∈ (D.chart k).times,
        (D.chart k).slice ⟨_, hh⟩ (D.toCarrier k ⟨L.center, L.center_mem⟩) =
          (xs (D.idx k)).point := by
      obtain ⟨h', hx⟩ := D.base k
      generalize xs (D.idx k) = X at h' hx ⊢
      obtain ⟨T', q⟩ := X
      intro hh
      exact eq_of_heq (MetricFlow.SpaceTime.mk.inj hx).2
    exact hb' _
  -- step 5: Proposition 9.16(a) at the centre (CP-3) and the reproduction step
  have hW' := hW k w hw _ hk₂ hk₃.le _ (subset_closure D.center_mem_space)
    ⟨L.center, L.center_mem⟩ (by
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 (half_pos D.ρ₀_pos))
  rw [hbase] at hW'
  have hrep := (P (some (D.idx k))).inv_four_mul_measure_ball_le_of_wassersteinOnePrimal_le
    (s := ⟨w, D.times_some k hw⟩) (T := ⟨_, D.times_some k hk₂⟩) hk₃.le
    (xs (D.idx k)).point (D.slice k hw ⟨L.center, L.center_mem⟩) hρ
    (hW'.trans (ENNReal.ofReal_le_ofReal hk₁.le))
  have hq : ENNReal.ofReal (stageMassConstOf n r αv a c₁) =
      4⁻¹ * ENNReal.ofReal (a / 2 * ChartRealization.ballVolumeConstant n (r / 2) αv c₁) := by
    rw [show stageMassConstOf n r αv a c₁ =
        4⁻¹ * (a / 2 * ChartRealization.ballVolumeConstant n (r / 2) αv c₁) by
          unfold stageMassConstOf
          ring,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  calc ENNReal.ofReal (stageMassConstOf n r αv a c₁)
      = 4⁻¹ * ENNReal.ofReal (a / 2 * ChartRealization.ballVolumeConstant n (r / 2) αv c₁) := hq
    _ ≤ 4⁻¹ * ((P (some (D.idx k))).conjugate.probability (xs (D.idx k)).time : Measure _)
          (Metric.ball (xs (D.idx k)).point c₁) := mul_le_mul_right hmass _
    _ ≤ 4⁻¹ * ((P (some (D.idx k))).conjugate.probability (xs (D.idx k)).time : Measure _)
          (Metric.ball (xs (D.idx k)).point (ρ / 2)) :=
        mul_le_mul_right (measure_mono (Metric.ball_subset_ball (by linarith))) _
    _ ≤ _ := hrep

end Chart

end Realization

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
