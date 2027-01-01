/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapSlice
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeedBProp916
import RicciFlow.Bamler.MetricFlow.StrictConvergenceTheorems
import RicciFlow.Bamler.MetricFlow.PointRepresentationStrict
import RicciFlow.Bamler.MetricFlow.PointRepresentationKernel
import RicciFlow.Bamler.MetricFlow.NaturalConvergence
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric
import RicciFlow.MeasureTheory.MetricVariance.Triangle

/-!
# Claim 9.23.4(e)–(g): conjugate heat kernels along the limit maps `φ_{∞,t}`, `t ∈ Q`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23, Claim 9.23.4 (`Cl_chi_infty_basic_prop`, arXiv v2
`synthflow31-arxiv-2.tex`, l.5631–5709), assertions (e), (f) and (g). For some `C^* < ∞`:

* (e) `d_{W₁}^{X^∞_{t₁}}(δ_{φ_{∞,t₁}(y)}, ν^∞_{φ_{∞,t₂}(y); t₁}) ≤ C^* √(t₂ - t₁)` for `y ∈ M'` and
  `t₁ ≤ t₂` in `Q`;
* (f) `d_{W₁}^{X^∞_t}(δ_{φ_{∞,t}(x')}, ν^∞_{x_∞; t}) ≤ C^* √(t(x_∞) - t)` for `t ∈ Q`,
  `t < t(x_∞)`;
* (g) for `t₁ ≤ t₂` in `Q`: if `y^*_1 = φ_{∞,t₁}(y'_1)` is an `H`-center of `y₂ ∈ X^∞_{t₂}` and
  `B_{g'_{t₁}}(y'_1, C^* √(t₂ - t₁)) ⊂ M'` is relatively compact, then `y₂ = φ_{∞,t₂}(y'_2)` for
  some `y'_2 ∈ M'` with `d_{g'_{t₂}}(y'_1, y'_2) ≤ C^* √(t₂ - t₁)`.

The data are a realization `D` of the flows (`Lemma923Map.Realization`, checkpoint CP-1a) and the
limit maps `Φ : LimitMap D` on the countable dense set `Q` of good times (Claim 9.23.3, checkpoint
CP-2). Assertions (a)–(d) of Claim 9.23.4 (the smooth identification of heat flows) are not
treated here.

## Corrected statements

* The domain is that of `LimitMap`: `M'` is `D.space`, `g'_t` is `D.limitMetric t`, and `t` ranges
  over `Φ.Q`, a countable dense set of good times of the shrunken window (`Realization.IsGoodTime`).
  The constant `C^*` is existential (it depends on `D`), not `C^*(α)`; `r_*` is not shrunk.
* (f) keeps the strict `t < t(x_∞)` of the paper.
* (g) is stated for `t₂ - t₁ ≤ δ`, with one `δ > 0` (and one `C^*`) for all times and points of `Q`
  and `M'`; on a window of length at most `δ` this is the printed statement. "Relatively compact
  in `M'`" is read as: the closure of the ball is compact and lies in `D.space`.
* The standing assumptions `Setting` of Section 9.4 are not a hypothesis: the realization carries
  the time-wise convergence along every subsequence (its field `timewise`), as in Claim 9.23.3.

## Proofs

(e) and (f) pass Proposition 9.16(a) to the limit, as in the paper: Proposition 9.16(a) in chart
form (`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated`) is
applied in the flows `X^{idx k}` at the chart points `toCarrier k p`, with the radius `ρ₀/2` and
the uniform room, curvature and window of the realization (no unscathed-`P` bridge). The slice
points converge by `LimitMap.tendsto`; their kernels converge in `W₁` by journal Theorem 6.13(b)
along a tail of the diagonal subsequence followed by Claim 9.23.1
(`Realization.eventually_wassersteinOnePrimal_kernel_le`); for (f) the witness points
`x_{idx k} → x_∞` within `𝔉` (`Realization.converges`) give the kernel convergence directly.

(g) follows the paper's approximation argument with one change. Approximants `y_{2,k} → y₂` in
`Z_{t₂}` (`Realization.exists_tendsto_embedding`, journal Theorem 6.19 at one time) have kernels
converging at `t₁`. The paper then takes `H`-centers `y^{**}_k` of `y_{2,k}`, applies
Proposition 9.16(b) at the chart preimage of `y^{**}_k`, and compares `d_{g^k_{t₁}}` and
`d_{g^k_{t₂}}` (metric equivalence across times). Here instead the slice point of `y'_1` is shown to
be an `H'`-center of `y_{2,k}`, `H' = (3 √H + 1)²` (`MetricFlow.isHCenter_of_edist_le`, via an
`H`-center and the square-root variance triangle inequality), and Proposition 9.16(b) with `H'`
(CP4's form `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated`) is
applied at the chart point of `y'_1` itself; the chart preimage of `y_{2,k}` lifts into the limit
domain by `room`, at `d_{g^k_{t₂}}`-distance `≤ C(H') √(t₂ - t₁)` from `y'_1`. The only time
distortion needed is the one-sided comparison
`Realization.exists_riemannianEDistOf_le_of_riemannianEDistOf_lt` of `g'_{t₂}`- and
`g'_{t₁}`-distances, proved from Proposition 9.16(a), the kernel contraction and chart balls
agreeing at the intrinsic time `t₁`; it places the lifted points in the compact closure of the
`g'_{t₁}`-ball. A cluster point is the preimage `y'_2`, identified through `LimitMap.tendsto`, the
continuity of `φ_{∞,t₂}` and the injectivity of the isometric embedding of `X^∞_{t₂}`. Hence `δ`
comes from `c(H')` of Proposition 9.16(b) and from `ρ₀`.

## Labels

The statements quantify over `Φ : LimitMap D`; a `LimitMap` exists under the mass hypothesis
`Realization.MassPos` (`Realization.exists_limitMap`, **C on `MassPos`**). Given `Φ`, nothing here
uses `MassPos`, `n ≠ 0` or a new hypothesis. (e), (f), (g) are **C** because of the corrected
domain and, for (g), short time; the chart forms of Proposition 9.16 they use are **P** (IC-55,
IC-64). (g) is stated in existential form, which is equivalent to the printed form at the times
of `Q`, where `φ_{∞,t}` is injective. The auxiliary results are
**P**.

## Main results

* `MetricFlow.IsHConcentrated.mono`, `MetricFlow.isHCenter_of_edist_le`: `H`-concentration and
  `H`-centers for a larger `H`.
* `Realization.exists_wassersteinOnePrimal_dirac_kernel_le`: Proposition 9.16(a) at the chart
  points of a realization, with one constant.
* `Realization.exists_tendsto_embedding`: approximation of points of `X^∞_t`, `t` good.
* `Realization.eventually_wassersteinOnePrimal_kernel_le`: Claim 9.23.1 for points converging in
  `Z_{t₂}` (Theorem 6.13(b) along a tail).
* `Realization.exists_riemannianEDistOf_le_of_riemannianEDistOf_lt`: short-time comparison of
  `d_{g'_{t₂}}` and `d_{g'_{t₁}}`.
* `LimitMap.wassersteinOnePrimal_dirac_kernel_le`: **Claim 9.23.4(e)**.
* `LimitMap.wassersteinOnePrimal_dirac_kernel_center_le`: **Claim 9.23.4(f)**.
* `LimitMap.exists_map_eq_of_isHCenter`: **Claim 9.23.4(g)**.

## Named constants (R-AIR / L7-W UC-E)

The constants above are universal functions of `H`, of the ratio `A = 4 (hi - lo)/ρ₀²` and of
`ρ₀`; the statements above hide them behind `∃`. The following expose them; each theorem above
that has a constant is now a corollary of its named-constant form, with unchanged statement. The
named-constant forms of Claims 9.23.4(e), (g) (`…_of_kernelSpeedLE`) are **C given
`KernelSpeedLE D Ca`**, on the grounds of the claims they restate (corrected domain; short time),
on `MassPos` through `Φ`; the constants, their `_pos`/`_spec` lemmas, `kernelSpeedLE_kspeedConst`
and the `centreStepH` lemmas are **P**; the labels above are unchanged (R-AIR15 F1). The universe
of these constants occurs only in their values: write `kspeedConst.{u}`, `centreConsts.{u}` and so
on (R-AIR15 A5).

* `kspeedConst`, `kspeedConst_spec`, `kspeedConst_pos`: the constant `Ca(H, A)` of
  Proposition 9.16(a) in chart form, named by `Classical.choose`.
* `centreConsts`, `centreConsts_spec`, `centreConsts_pos`: the constants `(c'(H), C'(H))` of
  Proposition 9.16(b) in chart form.
* `centreStepH`: `(3 √H + 1)²`; `limitCentreConst`, `limitCentreTime`: the constants
  `C^* = 8 Ca + 12 C'(H') + 1` and `δ = min (c'(H') ρ₀²) ((ρ₀ / (10 (C'(H') + Ca)))²)`,
  `H' = centreStepH H`, of Claim 9.23.4(g).
* `Realization.KernelSpeedLE D Ca`: Proposition 9.16(a) at the chart points of `D` with the constant
  `Ca`; `Realization.kernelSpeedLE_kspeedConst`: it holds with `kspeedConst H A'` for every
  `A' ≥ 4 (hi - lo)/ρ₀²`.
* `Realization.riemannianEDistOf_le_of_riemannianEDistOf_lt_of_kernelSpeedLE`,
  `LimitMap.wassersteinOnePrimal_dirac_kernel_le_of_kernelSpeedLE` (Claim 9.23.4(e) with
  `C^* = Ca`), `LimitMap.exists_map_eq_of_isHCenter_of_kernelSpeedLE` (Claim 9.23.4(g) with
  `limitCentreConst H Ca` and `limitCentreTime H Ca ρ₀`): the statements for a given `Ca`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- **`H`-concentration is monotone in `H`** (`Def_H_Concentration`): an `H`-concentrated flow is
`H'`-concentrated for every `H' ≥ H`. -/
theorem IsHConcentrated.mono {F : MetricFlow.{u} I} {H H' : ℝ≥0} (hF : F.IsHConcentrated H)
    (hHH' : H ≤ H') : F.IsHConcentrated H' := by
  intro s t hst x y
  refine (hF s t hst x y).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hHH') (sub_nonneg.2 hst)

/-- **A point near an `H`-center is an `H'`-center**: if `z` is an `H`-center of `x` (journal
Definition 3.24) and `d(z', z) ≤ b √(t - s)`, then `z'` is an `H'`-center of `x` for every
`H' ≥ (b + √H)²` (the square-root variance triangle inequality, journal Lemma 2.8). -/
theorem isHCenter_of_edist_le (F : MetricFlow.{u} I) {H H' : ℝ≥0} {s t : I} (hst : s ≤ t)
    {x : F.Slice t} {z z' : F.Slice s} (hz : F.IsHCenter H s t hst x z) {b : ℝ} (hb : 0 ≤ b)
    (hzz' : edist z' z ≤ ENNReal.ofReal (b * Real.sqrt ((t : ℝ) - s)))
    (hH' : (b + Real.sqrt H) ^ 2 ≤ H') : F.IsHCenter H' s t hst x z' := by
  have hΔ : 0 ≤ (t : ℝ) - s := sub_nonneg.2 hst
  have htri := metricVariance_rpow_half_triangle (Measure.dirac z') (Measure.dirac z)
    (F.kernel s t hst x)
  rw [metricVariance_dirac_dirac] at htri
  have h1 : (edist z' z ^ 2) ^ (1 / (2 : ℝ)) = edist z' z := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h2 : metricVariance (Measure.dirac z) (F.kernel s t hst x) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (Real.sqrt H * Real.sqrt ((t : ℝ) - s)) := by
    have h5 := ENNReal.rpow_le_rpow hz (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h6 : ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) =
        ENNReal.ofReal (Real.sqrt H * Real.sqrt ((t : ℝ) - s)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (NNReal.coe_nonneg H) hΔ)
        (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_eq_rpow, Real.sqrt_mul (NNReal.coe_nonneg H)]
    exact h5.trans_eq h6
  rw [h1] at htri
  have h3 : metricVariance (Measure.dirac z') (F.kernel s t hst x) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal ((b + Real.sqrt H) * Real.sqrt ((t : ℝ) - s)) := by
    refine htri.trans ((add_le_add hzz' h2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  have h4 : metricVariance (Measure.dirac z') (F.kernel s t hst x) =
      (metricVariance (Measure.dirac z') (F.kernel s t hst x) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  unfold IsHCenter
  rw [h4]
  refine (ENNReal.rpow_le_rpow h3 (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_two, mul_pow, Real.sq_sqrt hΔ]
  exact mul_le_mul_of_nonneg_right hH' hΔ

/-- **The kernel based at a chart point**: a conjugate heat kernel based at a space-time point
given by a regular chart is the kernel based at the corresponding slice point. -/
theorem RegularChart.kernelProbability_eq_of_toSpaceTime_eq
    {F : MetricFlow.{u} I} (φ : F.RegularChart) (a : φ.Carrier) (t : φ.times)
    {X : F.SpaceTime} (hX : φ.toSpaceTime (a, t) = X) (s : I) (hs : s ≤ X.time)
    (hs' : s ≤ ⟨t, φ.times_subset t.2⟩) :
    F.kernelProbability s X.time hs X.point = F.kernelProbability s _ hs' (φ.slice t a) := by
  subst hX
  rfl

end Bamler.MetricFlow

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- The push-forward of a Dirac probability is the Dirac probability of the image. -/
private theorem map_dirac_toProbabilityMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) (a : X) :
    (Measure.dirac a).toProbabilityMeasure.map f = (Measure.dirac (f a)).toProbabilityMeasure := by
  apply Subtype.ext
  exact Measure.map_dirac' hf a

/-! ### Named universal constants (R-AIR / L7-W UC-E)

The constants of Proposition 9.16(a) and (b) in chart form depend only on `H` and `A`, but the
theorems state them behind `∃`. They are named here by `Classical.choose`, so that the constants of
Claims 9.23.4(e)–(g) and 9.23.5(a)–(b) are explicit functions of them, of `H`, of `ρ₀` and of a
kernel-speed constant `Ca` (`Realization.KernelSpeedLE`). -/

/-- **The kernel-speed constant `Ca(H, A)`** of Proposition 9.16(a) / Lemma 9.19(a) in chart form,
dimension-free, named by `Classical.choose`
(`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated`). -/
def kspeedConst (H : ℝ≥0) (A : ℝ) : ℝ :=
  Classical.choose
    (RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated.{u} H A)

/-- **Proposition 9.16(a) in chart form with the named constant** `kspeedConst H A`: it is positive,
and for an `H`-concentrated, almost always intrinsic flow over a left-open interval, a regular
chart, `t₁ ≤ t₂` in the chart interval and `r > 0` with `t₂ - t₁ ≤ A r²`, the closure of
`B_{g_{t₂}}(p, r)` compact and `|Rm| ≤ r⁻²` on `P(p; r, -(t₂ - t₁))`,
`d_{W₁}(δ_{φ_{t₁}(p)}, ν_{φ_{t₂}(p); t₁}) ≤ kspeedConst H A √(t₂ - t₁)`. -/
theorem kspeedConst_spec (H : ℝ≥0) (A : ℝ) :
    0 < kspeedConst.{u} H A ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
      F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
      ∀ (φ : F.RegularChart),
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ ≤ t₂) {r : ℝ}, 0 < r → (t₂ : ℝ) - t₁ ≤ A * r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        wassersteinOnePrimal (Measure.dirac (φ.slice ⟨t₁, h₁⟩ p)).toProbabilityMeasure
            (F.kernelProbability t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p)) ≤
          ENNReal.ofReal (kspeedConst.{u} H A * Real.sqrt ((t₂ : ℝ) - t₁)) :=
  Classical.choose_spec
    (RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated.{u} H A)

/-- The kernel-speed constant `kspeedConst H A` is positive. -/
theorem kspeedConst_pos (H : ℝ≥0) (A : ℝ) : 0 < kspeedConst.{u} H A :=
  (kspeedConst_spec H A).1

/-- **The centre constants `(c'(H), C'(H))`** of Proposition 9.16(b) / Lemma 9.19(b) in chart
form, dimension-free, named by `Classical.choose`
(`RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated`): the time scale
`c'` and the displacement constant `C'`. -/
def centreConsts (H : ℝ≥0) : ℝ × ℝ :=
  (Classical.choose
      (RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated.{u} H),
    Classical.choose (Classical.choose_spec
      (RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated.{u} H)))

/-- The centre constants `centreConsts H` are positive. -/
theorem centreConsts_pos (H : ℝ≥0) : 0 < (centreConsts.{u} H).1 ∧ 0 < (centreConsts.{u} H).2 :=
  ⟨(Classical.choose_spec (Classical.choose_spec
      (RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated.{u} H))).1,
    (Classical.choose_spec (Classical.choose_spec
      (RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated.{u} H))).2.1⟩

/-- **Proposition 9.16(b) in chart form with the named constants** `(c', C') = centreConsts H`:
for an `H`-concentrated, almost always intrinsic flow over a left-open interval, a regular chart,
`t₁ ≤ t₂` in the chart interval with `t₁` relatively interior, and `r > 0` with
`t₂ - t₁ ≤ c' r²`, the closure of `B_{g_{t₂}}(p, r)` compact and `|Rm| ≤ r⁻²` on
`P(p; r, -(t₂ - t₁))`: if `φ_{t₁}(p)` is an `H`-center of `y ∈ F_{t₂}`, then `y = φ_{t₂}(q)` with
`d_{g_{t₂}}(p, q) < 99 r/100`, `d_{g_{t₂}}(p, q) ≤ C' √(t₂ - t₁)` and
`d(φ_{t₂}(p), y) ≤ C' √(t₂ - t₁)`. -/
theorem centreConsts_spec (H : ℝ≥0) :
    ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
      F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
      ∀ (φ : F.RegularChart),
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ ≤ t₂), (t₁ : ℝ) ∈ φ.openTimes → ∀ {r : ℝ}, 0 < r →
        (t₂ : ℝ) - t₁ ≤ (centreConsts.{u} H).1 * r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        ∀ y : F.Slice t₂, F.IsHCenter H t₁ t₂ h₁₂ y (φ.slice ⟨t₁, h₁⟩ p) →
          ∃ q, φ.slice ⟨t₂, h₂⟩ q = y ∧
            riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal (99 / 100 * r) ∧
            riemannianEDistOf (φ.metric t₂) p q ≤
              ENNReal.ofReal ((centreConsts.{u} H).2 * Real.sqrt ((t₂ : ℝ) - t₁)) ∧
            edist (φ.slice ⟨t₂, h₂⟩ p) y ≤
              ENNReal.ofReal ((centreConsts.{u} H).2 * Real.sqrt ((t₂ : ℝ) - t₁)) :=
  (Classical.choose_spec (Classical.choose_spec
    (RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated.{u} H))).2.2

/-- **The concentration constant `(3 √H + 1)²` of a transported center**: a point within
`(2 √H + 1) √(t - s)` of an `H`-center is an `H'`-center for `H' = (3 √H + 1)²`
(`MetricFlow.isHCenter_of_edist_le`). Claims 9.23.4(g) and 9.23.5(b) apply Proposition 9.16(b) at
this constant. -/
def centreStepH (H : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal ((3 * Real.sqrt H + 1) ^ 2)

/-- The value of `centreStepH H`: `(3 √H + 1)²`. -/
theorem coe_centreStepH (H : ℝ≥0) : (centreStepH H : ℝ) = (3 * Real.sqrt H + 1) ^ 2 :=
  Real.coe_toNNReal _ (sq_nonneg _)

/-- `H ≤ centreStepH H`. -/
theorem le_centreStepH (H : ℝ≥0) : H ≤ centreStepH H := by
  rw [← NNReal.coe_le_coe, coe_centreStepH]
  nlinarith [Real.sq_sqrt (NNReal.coe_nonneg H), Real.sqrt_nonneg (H : ℝ)]

/-- **The constant `C^*` of Claim 9.23.4(g)** for `H`-centers and a kernel-speed constant `Ca`
(`LimitMap.exists_map_eq_of_isHCenter_of_kernelSpeedLE`): `8 Ca + 12 C'(H') + 1`, where
`H' = centreStepH H = (3 √H + 1)²` and `C'(H') = (centreConsts H').2`. -/
def limitCentreConst (H : ℝ≥0) (Ca : ℝ) : ℝ :=
  8 * Ca + 12 * (centreConsts.{u} (centreStepH H)).2 + 1

/-- **The time `δ` of Claim 9.23.4(g)** for `H`-centers, a kernel-speed constant `Ca` and the
radius `ρ₀` of a realization (`LimitMap.exists_map_eq_of_isHCenter_of_kernelSpeedLE`):
`min (c'(H') ρ₀²) ((ρ₀ / (10 (C'(H') + Ca)))²)`, where `H' = centreStepH H` and
`(c'(H'), C'(H')) = centreConsts H'`. -/
def limitCentreTime (H : ℝ≥0) (Ca ρ₀ : ℝ) : ℝ :=
  min ((centreConsts.{u} (centreStepH H)).1 * ρ₀ ^ 2)
    ((ρ₀ / (10 * ((centreConsts.{u} (centreStepH H)).2 + Ca))) ^ 2)

/-- The constant `limitCentreConst H Ca` is positive for `Ca ≥ 0`. -/
theorem limitCentreConst_pos {Ca : ℝ} (hCa : 0 ≤ Ca) : 0 < limitCentreConst.{u} H Ca := by
  have hC' := (centreConsts_pos.{u} (centreStepH H)).2
  unfold limitCentreConst
  positivity

/-- The time `limitCentreTime H Ca ρ₀` is positive for `Ca ≥ 0` and `ρ₀ > 0`. -/
theorem limitCentreTime_pos {Ca ρ₀ : ℝ} (hCa : 0 ≤ Ca) (hρ₀ : 0 < ρ₀) :
    0 < limitCentreTime.{u} H Ca ρ₀ := by
  obtain ⟨hc', hC'⟩ := centreConsts_pos.{u} (centreStepH H)
  unfold limitCentreTime
  positivity

/-! ### Estimates in the flows of a realization -/

namespace Realization

variable (D : Realization P C J H L τ xInf xs)

/-- **A realization has a good time**: the good times are dense in the nonempty window
(`Realization.exists_countable_dense_isGoodTime`). -/
theorem exists_isGoodTime : ∃ w, D.IsGoodTime w := by
  obtain ⟨Q, -, hQ, hd⟩ := D.exists_countable_dense_isGoodTime
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 D.lo_lt_hi
  obtain ⟨w, hw⟩ := closure_nonempty_iff.1 ⟨x, hd hx⟩
  exact ⟨w, hQ w hw⟩

/-- The flows `X^{idx k}` of a realization satisfy the hypotheses of Proposition 9.16: their
time domains are left-open intervals, and they are `H`-concentrated and almost always intrinsic
(the standing assumptions along `idx`, field `timewise` at a good time). -/
private theorem flow_facts (k : ℕ) :
    (P (some (D.idx k))).times.OrdConnected ∧
      (∀ t ∈ (P (some (D.idx k))).times, ∃ s ∈ (P (some (D.idx k))).times, s < t) ∧
      (P (some (D.idx k))).flow.IsHConcentrated H ∧
      (P (some (D.idx k))).flow.IsAlmostAlwaysIntrinsic := by
  obtain ⟨w₀, hw₀⟩ := D.exists_isGoodTime
  have hS := D.timewise w₀ ⟨(P none).subset (D.times_none hw₀.1), hw₀.2.1⟩ id strictMono_id
  have heq : (P (some (D.idx k))).times = I (some (D.idx k)) :=
    (P _).subset.antisymm (hS.fullyDefined (some k))
  refine ⟨hS.ordConnected_times (some k), fun t ht => ?_, hS.hConcentrated (some k),
    hS.almostAlwaysIntrinsic k⟩
  rw [heq] at ht ⊢
  exact hS.leftOpen (some k) t ht

/-- **Proposition 9.16(a) at the chart points of a realization, with the constant `Ca`**, as a
predicate (R-AIR / L7-W UC-E): for all `k`, all `w₁ ≤ w₂` in the window, `p` in the closure of
`M'` and `q` in the limit domain with `d_{φ_k^* g_{w₂}}(p, q) < ρ₀/2`,
`d_{W₁}(δ_{φ_{k,w₁}(q)}, ν^{idx k}_{φ_{k,w₂}(q); w₁}) ≤ Ca √(w₂ - w₁)`. This is the conclusion of
`Realization.exists_wassersteinOnePrimal_dirac_kernel_le`; it holds with the named constant
`kspeedConst H A'` for every `A' ≥ 4 (hi - lo)/ρ₀²` (`Realization.kernelSpeedLE_kspeedConst`). -/
def KernelSpeedLE (Ca : ℝ) : Prop :=
  ∀ k, ∀ w₁ (hw₁ : w₁ ∈ Ioo D.lo D.hi) w₂ (hw₂ : w₂ ∈ Ioo D.lo D.hi)
    (h : w₁ ≤ w₂), ∀ p ∈ closure D.space, ∀ q : L.domain,
      riemannianEDistOf (L.pullback k (w₂ - τ (L.sub k))) p q < ENNReal.ofReal (D.ρ₀ / 2) →
      wassersteinOnePrimal (Measure.dirac (D.slice k hw₁ q)).toProbabilityMeasure
        ((P (some (D.idx k))).flow.kernelProbability ⟨w₁, D.times_some k hw₁⟩
          ⟨w₂, D.times_some k hw₂⟩ h (D.slice k hw₂ q)) ≤
        ENNReal.ofReal (Ca * Real.sqrt (w₂ - w₁))

/-- **Proposition 9.16(a) at the chart points of a realization, with the named constant**
(R-AIR / L7-W UC-E): for every `A' ≥ 4 (hi - lo)/ρ₀²`, `KernelSpeedLE D (kspeedConst H A')`.
Proposition 9.16(a) in chart form (`kspeedConst_spec`) is applied at the chart point
`toCarrier k q` with radius `ρ₀/2`, since `w₂ - w₁ ≤ hi - lo ≤ A' (ρ₀/2)²`; the compactness and
curvature hypotheses come from the fields `room` and `curvature` at `p`, since the `ρ₀/2`-ball
about `q` lies in the `ρ₀`-ball about `p`. -/
theorem kernelSpeedLE_kspeedConst {A' : ℝ} (hA : 4 * (D.hi - D.lo) / D.ρ₀ ^ 2 ≤ A') :
    D.KernelSpeedLE (kspeedConst.{u} H A') := by
  obtain ⟨-, hW⟩ := kspeedConst_spec.{u} H A'
  intro k w₁ hw₁ w₂ hw₂ h p hp q hpq
  obtain ⟨hord, hleft, hH, hai⟩ := D.flow_facts k
  have hρ := D.ρ₀_pos
  have h₁ : w₁ ∈ (D.chart k).times := (D.window_openTimes k (Ioo_subset_Icc_self hw₁)).1
  have h₂ : w₂ ∈ (D.chart k).times := (D.window_openTimes k (Ioo_subset_Icc_self hw₂)).1
  have hd : riemannianEDistOf (I := 𝓡 (D.chart k).dim) ((D.chart k).metric w₂)
      (D.toCarrier k p) (D.toCarrier k q) < ENNReal.ofReal (D.ρ₀ / 2) :=
    (D.dist_le k w₂ hw₂ p q).trans_lt hpq
  have hball : {z | riemannianEDistOf (I := 𝓡 (D.chart k).dim) ((D.chart k).metric w₂)
      (D.toCarrier k q) z < ENNReal.ofReal (D.ρ₀ / 2)} ⊆
      riemannianBallOf ((D.chart k).metric w₂) (D.toCarrier k p) D.ρ₀ := by
    intro z hz
    change riemannianEDistOf _ _ _ < _
    calc _ ≤ riemannianEDistOf (I := 𝓡 (D.chart k).dim) ((D.chart k).metric w₂)
          (D.toCarrier k p) (D.toCarrier k q) +
          riemannianEDistOf (I := 𝓡 (D.chart k).dim) ((D.chart k).metric w₂)
          (D.toCarrier k q) z := riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (D.ρ₀ / 2) + ENNReal.ofReal (D.ρ₀ / 2) := ENNReal.add_lt_add hd hz
      _ = ENNReal.ofReal D.ρ₀ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hcpt := (D.room k w₂ hw₂ p hp).1.of_isClosed_subset isClosed_closure
    (closure_mono hball)
  refine hW (P (some (D.idx k))).flow hord hleft hH hai (D.chart k) (D.toCarrier k q)
    ⟨w₁, D.times_some k hw₁⟩ ⟨w₂, D.times_some k hw₂⟩ h₁ h₂ h (half_pos hρ) ?_ hcpt ?_
  · change w₂ - w₁ ≤ A' * (D.ρ₀ / 2) ^ 2
    have h4 : 4 * (D.hi - D.lo) / D.ρ₀ ^ 2 * (D.ρ₀ / 2) ^ 2 = D.hi - D.lo := by
      field_simp
      ring
    have hmul := mul_le_mul_of_nonneg_right hA (sq_nonneg (D.ρ₀ / 2))
    linarith [hw₁.1, hw₂.2]
  · intro z hz
    have hz' : z ∈ Bamler.StdParabolic.parabolicNbhd (D.chart k).metric (D.toCarrier k p) w₂
        D.ρ₀ (-(w₂ - w₁)) := ⟨hz.1, hball hz.2⟩
    refine (D.curvature k p hp w₁ hw₁ w₂ hw₂ h z hz').trans ?_
    gcongr
    linarith

/-- **Proposition 9.16(a) at the chart points of a realization**, with one constant `Ca`: for all
`k`, all `w₁ ≤ w₂` in the window, `p` in the closure of `M'` and `q` in the limit domain with
`d_{φ_k^* g_{w₂}}(p, q) < ρ₀/2`,
`d_{W₁}(δ_{φ_{k,w₁}(q)}, ν^{idx k}_{φ_{k,w₂}(q); w₁}) ≤ Ca √(w₂ - w₁)`.
Proposition 9.16(a) in chart form
(`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated`) is applied
at the chart point `toCarrier k q` with radius `ρ₀/2` and `A = 4 (hi - lo)/ρ₀²`; the compactness and
curvature hypotheses come from the fields `room` and `curvature` at `p`, since the `ρ₀/2`-ball
about `q` lies in the `ρ₀`-ball about `p`. Corollary of `Realization.kernelSpeedLE_kspeedConst`,
with `Ca = kspeedConst H (4 (hi - lo)/ρ₀²)`. -/
theorem exists_wassersteinOnePrimal_dirac_kernel_le :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ k, ∀ w₁ (hw₁ : w₁ ∈ Ioo D.lo D.hi) w₂ (hw₂ : w₂ ∈ Ioo D.lo D.hi)
      (h : w₁ ≤ w₂), ∀ p ∈ closure D.space, ∀ q : L.domain,
        riemannianEDistOf (L.pullback k (w₂ - τ (L.sub k))) p q < ENNReal.ofReal (D.ρ₀ / 2) →
        wassersteinOnePrimal (Measure.dirac (D.slice k hw₁ q)).toProbabilityMeasure
          ((P (some (D.idx k))).flow.kernelProbability ⟨w₁, D.times_some k hw₁⟩
            ⟨w₂, D.times_some k hw₂⟩ h (D.slice k hw₂ q)) ≤
          ENNReal.ofReal (Ca * Real.sqrt (w₂ - w₁)) :=
  ⟨kspeedConst.{u} H (4 * (D.hi - D.lo) / D.ρ₀ ^ 2), kspeedConst_pos _ _,
    D.kernelSpeedLE_kspeedConst le_rfl⟩

/-- **Approximation at a good time** (journal Theorem 6.19 at one time): along a subsequence `ρ`
of the realization at whose flows a good time `w` is embedded, every point of `X^∞_w` is the
limit in `Z_w` of points of the slices `X^{idx (ρ n)}_w`: the conjugate heat measures converge in
`W₁` at the time-wise time `w` (Lemma 6.9), and the limit measure has full support
(`Correspondence.exists_tendsto_embedding_of_strictlyConvergesWithin`). -/
theorem exists_tendsto_embedding {w : ℝ} (hg : D.IsGoodTime w) {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    (hw : ∀ n, w ∈ C.times (some (D.idx (ρ n))))
    (x : (P none).flow.Slice ⟨w, D.times_none hg.1⟩) :
    ∃ z : ∀ n, (P (some (D.idx (ρ n)))).flow.Slice ⟨w, D.times_some (ρ n) hg.1⟩,
      Tendsto (fun n => C.embedding (some (D.idx (ρ n))) ⟨w, hw n⟩ (z n)) atTop
        (𝓝 (C.embedding none ⟨w, hg.2.2.1⟩ x)) := by
  have hS := D.timewise w ⟨(P none).subset (D.times_none hg.1), hg.2.1⟩ ρ hρ
  have hT : ∀ o, w ∈ (C.reindex (Option.map (D.idx ∘ ρ))).times o := by
    rintro (_ | n)
    · exact hg.2.2.1
    · exact hw n
  obtain ⟨hC, -, hW⟩ := hS.converges.conjugateFlowConvergesWithinOnCompacts.exists_tendsto_at
    (t := w) (mem_union_right _ (mem_singleton w)) (D.times_none hg.1)
  let μ : ∀ o, ProbabilityMeasure ((P (o.map (D.idx ∘ ρ))).flow.Slice
      ⟨w, (C.reindex (Option.map (D.idx ∘ ρ))).subset_domain o (hT o)⟩) :=
    fun o => (P (o.map (D.idx ∘ ρ))).conjugate.probability
      ⟨w, (C.reindex (Option.map (D.idx ∘ ρ))).subset_domain o (hT o)⟩
  have hμ : (C.reindex (Option.map (D.idx ∘ ρ))).StrictlyConvergesWithin hT μ := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    filter_upwards [hW ε hε] with n hn
    exact hn (D.times_some (ρ n) hg.1) (hT (some n))
  exact (C.reindex (Option.map (D.idx ∘ ρ))).exists_tendsto_embedding_of_strictlyConvergesWithin
    hT μ hμ ((P none).fullSupport _) x

/-- **Claim 9.23.1 for points converging in `Z`** (journal Theorem 6.13(b) along a tail of the
subsequence, then Claim 9.23.1): let `w₁ < w₂` be good times and `ρ` a subsequence of the
realization at whose flows `w₂` is embedded. If points `z n ∈ X^{idx (ρ n)}_{w₂}` converge in
`Z_{w₂}` to `x ∈ X^∞_{w₂}`, then their conjugate heat kernels at `w₁` converge, after embedding, in
the `W₁` distance of `Z_{w₁}`. -/
theorem eventually_wassersteinOnePrimal_kernel_le {w₁ w₂ : ℝ} (hg₁ : D.IsGoodTime w₁)
    (hg₂ : D.IsGoodTime w₂) (hlt : w₁ < w₂) {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    (hw₂ : ∀ n, w₂ ∈ C.times (some (D.idx (ρ n))))
    (z : ∀ n, (P (some (D.idx (ρ n)))).flow.Slice ⟨w₂, D.times_some (ρ n) hg₂.1⟩)
    (x : (P none).flow.Slice ⟨w₂, D.times_none hg₂.1⟩)
    (hz : Tendsto (fun n => C.embedding (some (D.idx (ρ n))) ⟨w₂, hw₂ n⟩ (z n)) atTop
      (𝓝 (C.embedding none ⟨w₂, hg₂.2.2.1⟩ x)))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ hc : w₁ ∈ C.times (some (D.idx (ρ n))),
      wassersteinOnePrimal
        (((P (some (D.idx (ρ n)))).flow.kernelProbability ⟨w₁, D.times_some (ρ n) hg₁.1⟩
          ⟨w₂, D.times_some (ρ n) hg₂.1⟩ hlt.le (z n)).map
            (C.embedding (some (D.idx (ρ n))) ⟨w₁, hc⟩))
        (((P none).flow.kernelProbability ⟨w₁, D.times_none hg₁.1⟩ ⟨w₂, D.times_none hg₂.1⟩
          hlt.le x).map (C.embedding none ⟨w₁, hg₁.2.2.1⟩)) ≤ ε := by
  have hS₂ := D.timewise w₂ ⟨(P none).subset (D.times_none hg₂.1), hg₂.2.1⟩ ρ hρ
  have hS₁ := D.timewise w₁ ⟨(P none).subset (D.times_none hg₁.1), hg₁.2.1⟩ ρ hρ
  have hT : ∀ o, w₂ ∈ (C.reindex (Option.map (D.idx ∘ ρ))).times o := by
    rintro (_ | n)
    · exact hg₂.2.2.1
    · exact hw₂ n
  let xx : ∀ o, (P (o.map (D.idx ∘ ρ))).flow.Slice
      ⟨w₂, (C.reindex (Option.map (D.idx ∘ ρ))).subset_domain o (hT o)⟩ := fun o =>
    match o with
    | none => x
    | some n => z n
  have hpt := (hS₂.converges.pointConvergesWithin (hS₂.ordConnected none) hT
    (mem_union_right _ (mem_singleton w₂)) xx hz).1
  obtain ⟨-, h⟩ := hS₁.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin hpt
    (mem_union_right _ (mem_singleton w₁)) ((P none).subset (D.times_none hg₁.1)) hlt
  filter_upwards [h ε hε] with n hn hc
  exact hn ⟨hc, hg₁.2.2.1⟩ hlt

open DifferentialGeometry.Geometry.Riemannian in
/-- **Short-time comparison of the limit metrics across times, for a kernel-speed constant `Ca`**
(R-AIR / L7-W UC-E): if `KernelSpeedLE D Ca` and `Ca > 0`, then for good times `w₁ ≤ w₂`, points
`p` of the closure of `M'` and radii `ρ' ≤ ρ₀/2` and `R` with `2 Ca √(w₂ - w₁) + ρ' < ρ₀`,
`4 (2 Ca √(w₂ - w₁) + ρ') < R` and the closure of the `g'_{w₁}`-ball `B(p, R)` compact,
`d_{g'_{w₂}}(p, q) < ρ'` implies `d_{g'_{w₁}}(p, q) ≤ 2 (2 Ca √(w₂ - w₁) + ρ')`. The proof is that
of `Realization.exists_riemannianEDistOf_le_of_riemannianEDistOf_lt`. -/
theorem riemannianEDistOf_le_of_riemannianEDistOf_lt_of_kernelSpeedLE {Ca : ℝ}
    (hW : D.KernelSpeedLE Ca) (hCa : 0 < Ca) :
    ∀ w₁ w₂ : ℝ, D.IsGoodTime w₁ → D.IsGoodTime w₂ → w₁ ≤ w₂ →
      ∀ p ∈ closure D.space, ∀ ρ' R : ℝ, ρ' ≤ D.ρ₀ / 2 →
        2 * Ca * Real.sqrt (w₂ - w₁) + ρ' < D.ρ₀ →
        4 * (2 * Ca * Real.sqrt (w₂ - w₁) + ρ') < R →
        IsCompact (closure (riemannianBallOf (D.limitMetric w₁) p R)) →
        ∀ q : L.domain, riemannianEDistOf (D.limitMetric w₂) p q < ENNReal.ofReal ρ' →
          riemannianEDistOf (D.limitMetric w₁) p q ≤
            ENNReal.ofReal (2 * (2 * Ca * Real.sqrt (w₂ - w₁) + ρ')) := by
  intro w₁ w₂ g₁ g₂ h p hp ρ' R hρ' hsum hR hK q hq
  have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have hρ'0 : 0 < ρ' := ENNReal.ofReal_pos.1 (bot_le.trans_lt hq)
  set X := 2 * Ca * Real.sqrt (w₂ - w₁) + ρ' with hX
  have hX0 : 0 ≤ X := by positivity
  -- the pulled-back distance at `w₂` is eventually `< ρ'`
  have hupper : ∀ K : Set L.domain, IsCompact K → ∀ B : ℝ, 1 < B → ∀ᶠ k in atTop, ∀ z ∈ K,
      ∀ v : TangentSpace 𝓘(ℝ, E) z, (L.pullback k (w₂ - τ (L.sub k))).inner z v v ≤
        B ^ 2 * (D.limitMetric w₂).inner z v v := by
    intro K hK B hB
    filter_upwards [D.eventually_quadratic_bounds g₂.1 hK (ε := B ^ 2 - 1) (by nlinarith)]
      with k hk z hz v
    have h' := (hk z hz v).2
    rwa [show 1 + (B ^ 2 - 1) = B ^ 2 by ring] at h'
  have hev₁ := eventually_riemannianEDistOf_lt_of_compact_metric_upper (D.limitMetric w₂)
    (fun k => L.pullback k (w₂ - τ (L.sub k))) hupper p q hq
  have hev₂ := D.eventually_quadratic_bounds g₁.1 hK (ε := 3 / 4) (by norm_num)
  obtain ⟨k, hk₁, hk₂⟩ := (hev₁.and hev₂).exists
  -- the chart estimates in `X^{idx k}`
  have hWp := hW k w₁ g₁.1 w₂ g₂.1 h p hp p (by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (half_pos D.ρ₀_pos))
  have hWq := hW k w₁ g₁.1 w₂ g₂.1 h p hp q (hk₁.trans_le (ENNReal.ofReal_le_ofReal hρ'))
  have hmid := ((P (some (D.idx k))).flow.wassersteinOnePrimal_kernel_le_edist
    ⟨w₁, D.times_some k g₁.1⟩ ⟨w₂, D.times_some k g₂.1⟩ h (D.slice k g₂.1 p)
    (D.slice k g₂.1 q)).trans ((D.edist_slice_le k g₂.1 p q).trans hk₁.le)
  have hed : edist (D.slice k g₁.1 p) (D.slice k g₁.1 q) ≤ ENNReal.ofReal X := by
    rw [← wassersteinOnePrimal_dirac_dirac_of_borel]
    set Kp := (P (some (D.idx k))).flow.kernelProbability ⟨w₁, D.times_some k g₁.1⟩
      ⟨w₂, D.times_some k g₂.1⟩ h (D.slice k g₂.1 p)
    set Kq := (P (some (D.idx k))).flow.kernelProbability ⟨w₁, D.times_some k g₁.1⟩
      ⟨w₂, D.times_some k g₂.1⟩ h (D.slice k g₂.1 q)
    refine (wassersteinOnePrimal_triangle _ Kp _).trans ((add_le_add le_rfl
      (wassersteinOnePrimal_triangle Kp Kq _)).trans ?_)
    rw [wassersteinOnePrimal_comm (Measure.dirac (D.slice k g₁.1 q)).toProbabilityMeasure] at hWq
    refine (add_le_add hWp (add_le_add hmid hWq)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hpq : riemannianEDistOf (L.pullback k (w₁ - τ (L.sub k))) p q ≤ ENNReal.ofReal X := by
    rw [← D.edist_slice_eq_riemannianEDistOf k g₁.1 (g₁.2.2.2.2 k) hp q
      (hed.trans_lt ((ENNReal.ofReal_lt_ofReal_iff D.ρ₀_pos).2 hsum))]
    exact hed
  -- the lower comparison on the compact ball at `w₁`
  have hlow := riemannianEDistOf_le_of_metric_lower_on_ball (D.limitMetric w₁)
    (L.pullback k (w₁ - τ (L.sub k))) p q (c := 1 / 2) (R := R / 2) (by norm_num)
    (fun z hz v => ?_) ?_
  · refine hlow.trans (ENNReal.ofReal_le_ofReal ?_)
    have h' := ENNReal.toReal_le_of_le_ofReal hX0 hpq
    rw [div_div_eq_mul_div, div_one]
    linarith
  · have hR0 : 0 < R := by linarith
    have hzK : z ∈ closure (riemannianBallOf (D.limitMetric w₁) p R) :=
      subset_closure (hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR0).2 (by linarith)))
    have h' := (hk₂ z hzK v).1
    nlinarith [(D.limitMetric w₁).inner z v v]
  · refine hpq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))

open DifferentialGeometry.Geometry.Riemannian in
/-- **Short-time comparison of the limit metrics across times** (the time distortion used in
Claim 9.23.4(g)): there is `Ca > 0` such that for good times `w₁ ≤ w₂`, points `p` of the closure
of `M'` and radii `ρ' ≤ ρ₀/2` and `R` with `2 Ca √(w₂ - w₁) + ρ' < ρ₀`,
`4 (2 Ca √(w₂ - w₁) + ρ') < R` and the closure of the `g'_{w₁}`-ball `B(p, R)` compact,
`d_{g'_{w₂}}(p, q) < ρ'` implies `d_{g'_{w₁}}(p, q) ≤ 2 (2 Ca √(w₂ - w₁) + ρ')`.
Proof in a flow `X^{idx k}` with `k` large: Proposition 9.16(a) at both chart points, the
contraction of conjugate heat kernels (`MetricFlow.wassersteinOnePrimal_kernel_le_edist`), chart
balls agreeing at the intrinsic time `w₁` (`Realization.edist_slice_eq_riemannianEDistOf`), and
the convergence of the pulled-back metrics to `g'_{w₁}` and `g'_{w₂}`. Corollary of
`Realization.riemannianEDistOf_le_of_riemannianEDistOf_lt_of_kernelSpeedLE`, with
`Ca = kspeedConst H (4 (hi - lo)/ρ₀²)`. -/
theorem exists_riemannianEDistOf_le_of_riemannianEDistOf_lt :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ w₁ w₂ : ℝ, D.IsGoodTime w₁ → D.IsGoodTime w₂ → w₁ ≤ w₂ →
      ∀ p ∈ closure D.space, ∀ ρ' R : ℝ, ρ' ≤ D.ρ₀ / 2 →
        2 * Ca * Real.sqrt (w₂ - w₁) + ρ' < D.ρ₀ →
        4 * (2 * Ca * Real.sqrt (w₂ - w₁) + ρ') < R →
        IsCompact (closure (riemannianBallOf (D.limitMetric w₁) p R)) →
        ∀ q : L.domain, riemannianEDistOf (D.limitMetric w₂) p q < ENNReal.ofReal ρ' →
          riemannianEDistOf (D.limitMetric w₁) p q ≤
            ENNReal.ofReal (2 * (2 * Ca * Real.sqrt (w₂ - w₁) + ρ')) :=
  ⟨kspeedConst.{u} H (4 * (D.hi - D.lo) / D.ρ₀ ^ 2), kspeedConst_pos _ _,
    D.riemannianEDistOf_le_of_riemannianEDistOf_lt_of_kernelSpeedLE
      (D.kernelSpeedLE_kspeedConst le_rfl) (kspeedConst_pos _ _)⟩

end Realization

/-! ### Claim 9.23.4(e)–(g) -/

variable {D : Realization P C J H L τ xInf xs}

/-- **The limit maps are pointwise limits of the slice maps** along any sequence of indices of the
diagonal subsequence tending to infinity, at which the time is embedded. -/
theorem LimitMap.tendsto_point (Φ : LimitMap D) {w : ℝ} (hw : w ∈ Φ.Q) (p : D.space)
    {ρ : ℕ → ℕ} (hρ : Tendsto ρ atTop atTop)
    (hc : ∀ n, w ∈ C.times (some (D.idx (Φ.d (ρ n))))) :
    Tendsto (fun n => C.embedding (some (D.idx (Φ.d (ρ n)))) ⟨w, hc n⟩
        (D.slice (Φ.d (ρ n)) (Φ.good w hw).1 p)) atTop
      (𝓝 (C.embedding none ⟨w, (Φ.good w hw).2.2.1⟩ (Φ.map w hw p))) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hKs : ({(p : L.domain)} : Set L.domain) ⊆ D.space := singleton_subset_iff.2 p.2
  filter_upwards [hρ.eventually (Φ.tendsto w hw _ hKs isCompact_singleton ε hε)] with n hn
  exact hn (hc n) p rfl

/-- **Claim 9.23.4(e) with the kernel-speed constant `Ca`** (R-AIR / L7-W UC-E): if
`KernelSpeedLE D Ca`, then for every `y ∈ M'` and all `t₁ ≤ t₂` in `Q`,
`d_{W₁}^{X^∞_{t₁}}(δ_{φ_{∞,t₁}(y)}, ν^∞_{φ_{∞,t₂}(y); t₁}) ≤ Ca √(t₂ - t₁)`; with
`Realization.kernelSpeedLE_kspeedConst`, `C^* = kspeedConst H A'` for every
`A' ≥ 4 (hi - lo)/ρ₀²`. The proof is that of `LimitMap.wassersteinOnePrimal_dirac_kernel_le`. -/
theorem LimitMap.wassersteinOnePrimal_dirac_kernel_le_of_kernelSpeedLE (Φ : LimitMap D) {Ca : ℝ}
    (hW : D.KernelSpeedLE Ca) :
    ∀ p : D.space, ∀ w₁ (h₁ : w₁ ∈ Φ.Q) w₂ (h₂ : w₂ ∈ Φ.Q) (h : w₁ ≤ w₂),
      wassersteinOnePrimal (Measure.dirac (Φ.map w₁ h₁ p)).toProbabilityMeasure
        ((P none).flow.kernelProbability ⟨w₁, D.times_none (Φ.good w₁ h₁).1⟩
          ⟨w₂, D.times_none (Φ.good w₂ h₂).1⟩ h (Φ.map w₂ h₂ p)) ≤
        ENNReal.ofReal (Ca * Real.sqrt (w₂ - w₁)) := by
  intro p w₁ h₁ w₂ h₂ h
  have g₁ := Φ.good w₁ h₁
  have g₂ := Φ.good w₂ h₂
  rcases h.eq_or_lt with heq | hlt
  · subst heq
    have hk : (P none).flow.kernelProbability ⟨w₁, D.times_none (Φ.good w₁ h₁).1⟩
        ⟨w₁, D.times_none (Φ.good w₁ h₂).1⟩ h (Φ.map w₁ h₂ p) =
        (Measure.dirac (Φ.map w₁ h₁ p)).toProbabilityMeasure :=
      (P none).flow.kernelProbability_self _ _
    rw [hk, wassersteinOnePrimal_self]
    exact bot_le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Φ.strictMono_d.tendsto_atTop.eventually
    (D.eventually_mem_times_some g₁.1 g₁.2.1)).and (Φ.strictMono_d.tendsto_atTop.eventually
    (D.eventually_mem_times_some g₂.1 g₂.2.1)))
  have hshift : Tendsto (fun n => n + N) atTop atTop := tendsto_add_atTop_nat N
  have hρ : StrictMono fun n => Φ.d (n + N) :=
    Φ.strictMono_d.comp fun a b hab => Nat.add_lt_add_right hab N
  have hc₁ : ∀ n, w₁ ∈ C.times (some (D.idx (Φ.d (n + N)))) := fun n => (hN (n + N) le_add_self).1
  have hc₂ : ∀ n, w₂ ∈ C.times (some (D.idx (Φ.d (n + N)))) := fun n => (hN (n + N) le_add_self).2
  have hz₁ := Φ.tendsto_point h₁ p hshift hc₁
  have hz₂ := Φ.tendsto_point h₂ p hshift hc₂
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη2 : (0 : ℝ≥0∞) < (η : ℝ≥0∞) / 2 :=
    ENNReal.half_pos (by exact_mod_cast hη.ne')
  obtain ⟨n, hn₁, hn₂⟩ := ((EMetric.tendsto_nhds.1 hz₁ _ hη2).and
    (D.eventually_wassersteinOnePrimal_kernel_le g₁ g₂ hlt hρ hc₂ _ _ hz₂ hη2)).exists
  have hW' := hW (Φ.d (n + N)) w₁ g₁.1 w₂ g₂.1 h p (subset_closure p.2) p (by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (half_pos D.ρ₀_pos))
  have hi := C.isometry_embedding none ⟨w₁, g₁.2.2.1⟩
  have hj := C.isometry_embedding (some (D.idx (Φ.d (n + N)))) ⟨w₁, hc₁ n⟩
  calc _ = wassersteinOnePrimal
        ((Measure.dirac (Φ.map w₁ h₁ p)).toProbabilityMeasure.map
          (C.embedding none ⟨w₁, g₁.2.2.1⟩))
        (((P none).flow.kernelProbability ⟨w₁, D.times_none g₁.1⟩
          ⟨w₂, D.times_none g₂.1⟩ h (Φ.map w₂ h₂ p)).map (C.embedding none ⟨w₁, g₁.2.2.1⟩)) :=
        (wassersteinOnePrimal_map_eq_of_complete_source _ _ hi).symm
    _ ≤ wassersteinOnePrimal
          ((Measure.dirac (Φ.map w₁ h₁ p)).toProbabilityMeasure.map
            (C.embedding none ⟨w₁, g₁.2.2.1⟩))
          ((Measure.dirac (D.slice (Φ.d (n + N)) g₁.1 p)).toProbabilityMeasure.map
            (C.embedding (some (D.idx (Φ.d (n + N)))) ⟨w₁, hc₁ n⟩)) +
        (wassersteinOnePrimal
          ((Measure.dirac (D.slice (Φ.d (n + N)) g₁.1 p)).toProbabilityMeasure.map
            (C.embedding (some (D.idx (Φ.d (n + N)))) ⟨w₁, hc₁ n⟩))
          (((P (some (D.idx (Φ.d (n + N))))).flow.kernelProbability
            ⟨w₁, D.times_some (Φ.d (n + N)) g₁.1⟩ ⟨w₂, D.times_some (Φ.d (n + N)) g₂.1⟩ h
            (D.slice (Φ.d (n + N)) g₂.1 p)).map
              (C.embedding (some (D.idx (Φ.d (n + N)))) ⟨w₁, hc₁ n⟩)) +
        wassersteinOnePrimal
          (((P (some (D.idx (Φ.d (n + N))))).flow.kernelProbability
            ⟨w₁, D.times_some (Φ.d (n + N)) g₁.1⟩ ⟨w₂, D.times_some (Φ.d (n + N)) g₂.1⟩ h
            (D.slice (Φ.d (n + N)) g₂.1 p)).map
              (C.embedding (some (D.idx (Φ.d (n + N)))) ⟨w₁, hc₁ n⟩))
          (((P none).flow.kernelProbability ⟨w₁, D.times_none g₁.1⟩
            ⟨w₂, D.times_none g₂.1⟩ h (Φ.map w₂ h₂ p)).map
              (C.embedding none ⟨w₁, g₁.2.2.1⟩))) :=
        (wassersteinOnePrimal_map_triangle _ _ _ hi hj hi).trans
          (add_le_add le_rfl (wassersteinOnePrimal_map_triangle _ _ _ hj hj hi))
    _ ≤ (η : ℝ≥0∞) / 2 + (ENNReal.ofReal (Ca * Real.sqrt (w₂ - w₁)) + (η : ℝ≥0∞) / 2) := by
        gcongr
        · rw [map_dirac_toProbabilityMeasure hi.continuous.measurable,
            map_dirac_toProbabilityMeasure hj.continuous.measurable,
            wassersteinOnePrimal_dirac_dirac_of_borel, edist_comm]
          exact hn₁.le
        · rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ hj]
          exact hW'
        · exact hn₂ (hc₁ n)
    _ = ENNReal.ofReal (Ca * Real.sqrt (w₂ - w₁)) + η := by
        rw [add_comm, add_assoc, ENNReal.add_halves]

/-- **Claim 9.23.4(e)** (`Cl_chi_infty_basic_prop`(e), l.5643–5644; corrected domain): there is
`C^* > 0` such that for every `y ∈ M'` and all `t₁ ≤ t₂` in `Q`,
`d_{W₁}^{X^∞_{t₁}}(δ_{φ_{∞,t₁}(y)}, ν^∞_{φ_{∞,t₂}(y); t₁}) ≤ C^* √(t₂ - t₁)`.
Proposition 9.16(a) in the flows `X^{idx k}` passes to the limit: the slice points converge
(`LimitMap.tendsto`) and so do their kernels
(`Realization.eventually_wassersteinOnePrimal_kernel_le`). **C**, inheriting the label of
Proposition 9.16(a). Corollary of `LimitMap.wassersteinOnePrimal_dirac_kernel_le_of_kernelSpeedLE`,
with `C^* = kspeedConst H (4 (hi - lo)/ρ₀²)`. -/
theorem LimitMap.wassersteinOnePrimal_dirac_kernel_le (Φ : LimitMap D) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ p : D.space, ∀ w₁ (h₁ : w₁ ∈ Φ.Q) w₂ (h₂ : w₂ ∈ Φ.Q) (h : w₁ ≤ w₂),
      wassersteinOnePrimal (Measure.dirac (Φ.map w₁ h₁ p)).toProbabilityMeasure
        ((P none).flow.kernelProbability ⟨w₁, D.times_none (Φ.good w₁ h₁).1⟩
          ⟨w₂, D.times_none (Φ.good w₂ h₂).1⟩ h (Φ.map w₂ h₂ p)) ≤
        ENNReal.ofReal (Cs * Real.sqrt (w₂ - w₁)) :=
  ⟨kspeedConst.{u} H (4 * (D.hi - D.lo) / D.ρ₀ ^ 2), kspeedConst_pos _ _,
    Φ.wassersteinOnePrimal_dirac_kernel_le_of_kernelSpeedLE (D.kernelSpeedLE_kspeedConst le_rfl)⟩

/-- **Claim 9.23.4(f)** (`Cl_chi_infty_basic_prop`(f), l.5645–5646; corrected domain, strict
`t < t(x_∞)` as printed): there is `C^* > 0` such that for every `t ∈ Q` with `t < t(x_∞)`,
`d_{W₁}^{X^∞_t}(δ_{φ_{∞,t}(x')}, ν^∞_{x_∞; t}) ≤ C^* √(t(x_∞) - t)`, `x'` the centre of the limit
domain. Proposition 9.16(a) in `X^{idx k}` between `t` and the base time `t(x_{idx k})` (the centre
goes to `x_{idx k}`, field `base`) passes to the limit: `x_{idx k} → x_∞` within `𝔉`
(Claim 9.23.1) and `t(x_{idx k}) → t(x_∞)`. **C** (corrected domain). -/
theorem LimitMap.wassersteinOnePrimal_dirac_kernel_center_le (Φ : LimitMap D) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ w (hw : w ∈ Φ.Q) (hlt : w < xInf.time),
      wassersteinOnePrimal
        (Measure.dirac
          (Φ.map w hw ⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩)).toProbabilityMeasure
        ((P none).flow.kernelProbability ⟨w, D.times_none (Φ.good w hw).1⟩ xInf.time hlt.le
          xInf.point) ≤
        ENNReal.ofReal (Cs * Real.sqrt (xInf.time - w)) := by
  obtain ⟨Ca, hCa, hW⟩ := D.exists_wassersteinOnePrimal_dirac_kernel_le
  refine ⟨Ca, hCa, fun w hw hlt => ?_⟩
  have g := Φ.good w hw
  set c : D.space := ⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩ with hcdef
  have hκ : StrictMono (D.idx ∘ Φ.d) := D.strictMono_idx.comp Φ.strictMono_d
  -- the base times converge to `t(x_∞)`
  have hT : Tendsto (fun k => ((xs (D.idx k)).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) :=
    D.tendsto_base_time.congr fun k => D.base_time k
  have hTd : Tendsto (fun m => ((xs (D.idx (Φ.d m))).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) :=
    hT.comp Φ.strictMono_d.tendsto_atTop
  -- Claim 9.23.1 for the witness points along `idx ∘ d`
  have hS := D.timewise w ⟨(P none).subset (D.times_none g.1), g.2.1⟩ Φ.d Φ.strictMono_d
  have hx := D.converges.comp_strictMono hκ
  obtain ⟨-, hker⟩ := hS.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin hx
    (mem_union_right _ (mem_singleton w)) ((P none).subset (D.times_none g.1)) hlt
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη2 : (0 : ℝ≥0∞) < (η : ℝ≥0∞) / 2 :=
    ENNReal.half_pos (by exact_mod_cast hη.ne')
  have hKs : ({(c : L.domain)} : Set L.domain) ⊆ D.space := singleton_subset_iff.2 c.2
  have hlim : Tendsto (fun m => ENNReal.ofReal (Ca * Real.sqrt
      (((xs (D.idx (Φ.d m))).time : ℝ) - w)) + (η : ℝ≥0∞)) atTop
      (𝓝 (ENNReal.ofReal (Ca * Real.sqrt ((xInf.time : ℝ) - w)) + (η : ℝ≥0∞))) := by
    refine Tendsto.add (ENNReal.tendsto_ofReal (Tendsto.const_mul Ca ?_)) tendsto_const_nhds
    exact (Real.continuous_sqrt.tendsto _).comp (hTd.sub_const w)
  refine ge_of_tendsto hlim ?_
  have hev₁ := Φ.strictMono_d.tendsto_atTop.eventually (D.eventually_mem_times_some g.1 g.2.1)
  have hev₂ := Φ.tendsto w hw _ hKs isCompact_singleton _
    (ENNReal.toReal_pos hη2.ne' (ENNReal.div_ne_top ENNReal.coe_ne_top two_ne_zero))
  have hev₃ := hTd.eventually (Ioo_mem_nhds D.time_mem.1 D.time_mem.2)
  have hev₄ := hTd.eventually (lt_mem_nhds hlt)
  filter_upwards [hev₁, hev₂, hev₃, hev₄, hker _ hη2] with m hm₁ hm₂ hm₃ hm₄ hm₅
  -- the chart estimate at the base point (Proposition 9.16(a))
  obtain ⟨hb, hbase⟩ := D.base (Φ.d m)
  have hW' := hW (Φ.d m) w g.1 _ hm₃ hm₄.le c (subset_closure c.2) c (by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (half_pos D.ρ₀_pos))
  have hker' := hm₅ ⟨hm₁, g.2.2.1⟩ hm₄
  have hkeq := (D.chart (Φ.d m)).kernelProbability_eq_of_toSpaceTime_eq _ _ hbase
    ⟨w, D.times_some (Φ.d m) g.1⟩ hm₄.le hm₄.le
  have hi := C.isometry_embedding none ⟨w, g.2.2.1⟩
  have hj := C.isometry_embedding (some (D.idx (Φ.d m))) ⟨w, hm₁⟩
  have hd : edist (C.embedding none ⟨w, g.2.2.1⟩ (Φ.map w hw c))
      (C.embedding (some (D.idx (Φ.d m))) ⟨w, hm₁⟩ (D.slice (Φ.d m) g.1 c)) ≤ (η : ℝ≥0∞) / 2 := by
    rw [edist_comm, edist_dist]
    refine (ENNReal.ofReal_le_ofReal (hm₂ hm₁ c rfl).le).trans_eq ?_
    exact ENNReal.ofReal_toReal (ENNReal.div_ne_top ENNReal.coe_ne_top two_ne_zero)
  calc _ = wassersteinOnePrimal
        ((Measure.dirac (Φ.map w hw c)).toProbabilityMeasure.map (C.embedding none ⟨w, g.2.2.1⟩))
        (((P none).flow.kernelProbability ⟨w, D.times_none g.1⟩ xInf.time hlt.le
          xInf.point).map (C.embedding none ⟨w, g.2.2.1⟩)) :=
        (wassersteinOnePrimal_map_eq_of_complete_source _ _ hi).symm
    _ ≤ wassersteinOnePrimal
          ((Measure.dirac (Φ.map w hw c)).toProbabilityMeasure.map
            (C.embedding none ⟨w, g.2.2.1⟩))
          ((Measure.dirac (D.slice (Φ.d m) g.1 c)).toProbabilityMeasure.map
            (C.embedding (some (D.idx (Φ.d m))) ⟨w, hm₁⟩)) +
        (wassersteinOnePrimal
          ((Measure.dirac (D.slice (Φ.d m) g.1 c)).toProbabilityMeasure.map
            (C.embedding (some (D.idx (Φ.d m))) ⟨w, hm₁⟩))
          (((P (some (D.idx (Φ.d m)))).flow.kernelProbability ⟨w, D.times_some (Φ.d m) g.1⟩
            (xs (D.idx (Φ.d m))).time hm₄.le (xs (D.idx (Φ.d m))).point).map
              (C.embedding (some (D.idx (Φ.d m))) ⟨w, hm₁⟩)) +
        wassersteinOnePrimal
          (((P (some (D.idx (Φ.d m)))).flow.kernelProbability ⟨w, D.times_some (Φ.d m) g.1⟩
            (xs (D.idx (Φ.d m))).time hm₄.le (xs (D.idx (Φ.d m))).point).map
              (C.embedding (some (D.idx (Φ.d m))) ⟨w, hm₁⟩))
          (((P none).flow.kernelProbability ⟨w, D.times_none g.1⟩ xInf.time hlt.le
            xInf.point).map (C.embedding none ⟨w, g.2.2.1⟩))) :=
        (wassersteinOnePrimal_map_triangle _ _ _ hi hj hi).trans
          (add_le_add le_rfl (wassersteinOnePrimal_map_triangle _ _ _ hj hj hi))
    _ ≤ (η : ℝ≥0∞) / 2 + (ENNReal.ofReal (Ca * Real.sqrt
          (((xs (D.idx (Φ.d m))).time : ℝ) - w)) + (η : ℝ≥0∞) / 2) := by
        gcongr
        · rw [map_dirac_toProbabilityMeasure hi.continuous.measurable,
            map_dirac_toProbabilityMeasure hj.continuous.measurable,
            wassersteinOnePrimal_dirac_dirac_of_borel]
          exact hd
        · rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ hj, hkeq]
          exact hW'
        · exact hker'
    _ = _ := by
        rw [add_comm, add_assoc, ENNReal.add_halves]

open DifferentialGeometry.Geometry.Riemannian in
/-- **Claim 9.23.4(g) with explicit constants** (R-AIR / L7-W UC-E): if `KernelSpeedLE D Ca` and
`Ca > 0`, then for all `t₁ ≤ t₂` in `Q` with `t₂ - t₁ ≤ δ` and every `y'_1 ∈ M'` whose
`g'_{t₁}`-ball `B(y'_1, C^* √(t₂ - t₁))` has compact closure contained in `M'`: if
`φ_{∞,t₁}(y'_1)` is an `H`-center of `y₂ ∈ X^∞_{t₂}`, then `y₂ = φ_{∞,t₂}(y'_2)` for some
`y'_2 ∈ M'` with `d_{g'_{t₂}}(y'_1, y'_2) ≤ C^* √(t₂ - t₁)`, where
`C^* = limitCentreConst H Ca = 8 Ca + 12 C'(H') + 1` and
`δ = limitCentreTime H Ca ρ₀ = min (c'(H') ρ₀²) ((ρ₀ / (10 (C'(H') + Ca)))²)`,
`H' = centreStepH H = (3 √H + 1)²`, `(c'(H'), C'(H')) = centreConsts H'`. The proof is that of
`LimitMap.exists_map_eq_of_isHCenter`. -/
theorem LimitMap.exists_map_eq_of_isHCenter_of_kernelSpeedLE (Φ : LimitMap D) {Ca : ℝ}
    (hW : D.KernelSpeedLE Ca) (hCa : 0 < Ca) :
    ∀ w₁ (h₁ : w₁ ∈ Φ.Q) w₂ (h₂ : w₂ ∈ Φ.Q) (h : w₁ ≤ w₂),
      w₂ - w₁ ≤ limitCentreTime.{u} H Ca D.ρ₀ → ∀ p₁ : D.space,
      IsCompact (closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (limitCentreConst.{u} H Ca * Real.sqrt (w₂ - w₁)))) →
      closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (limitCentreConst.{u} H Ca * Real.sqrt (w₂ - w₁))) ⊆ D.space →
      ∀ y₂ : (P none).flow.Slice ⟨w₂, D.times_none (Φ.good w₂ h₂).1⟩,
        (P none).flow.IsHCenter H ⟨w₁, D.times_none (Φ.good w₁ h₁).1⟩
          ⟨w₂, D.times_none (Φ.good w₂ h₂).1⟩ h y₂ (Φ.map w₁ h₁ p₁) →
        ∃ p₂ : D.space, Φ.map w₂ h₂ p₂ = y₂ ∧
          riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) p₂ ≤
            ENNReal.ofReal (limitCentreConst.{u} H Ca * Real.sqrt (w₂ - w₁)) := by
  have hLI := D.riemannianEDistOf_le_of_riemannianEDistOf_lt_of_kernelSpeedLE hW hCa
  have hH'coe := coe_centreStepH H
  have hHH' := le_centreStepH H
  obtain ⟨hc', hC'⟩ := centreConsts_pos.{u} (centreStepH H)
  have hb := @centreConsts_spec.{u} (centreStepH H)
  unfold limitCentreConst limitCentreTime
  set H' : ℝ≥0 := centreStepH H with hH'def
  set c' := (centreConsts.{u} H').1 with hc'def
  set C' := (centreConsts.{u} H').2 with hC'def
  have hρ₀ := D.ρ₀_pos
  intro w₁ h₁ w₂ h₂ h hδ p₁ hK hKs y₂ hy
  have g₁ := Φ.good w₁ h₁
  have g₂ := Φ.good w₂ h₂
  rcases h.eq_or_lt with heq | hlt
  · -- equal times: the `H`-center is the point itself
    subst heq
    refine ⟨p₁, ?_, by rw [riemannianEDistOf_self]; exact bot_le⟩
    have hk : (P none).flow.kernel ⟨w₁, D.times_none (Φ.good w₁ h₁).1⟩
        ⟨w₁, D.times_none (Φ.good w₁ h₂).1⟩ h y₂ = Measure.dirac y₂ := by
      rw [(P none).flow.kernel_refl, ProbabilityTheory.Kernel.id_apply]
    unfold MetricFlow.IsHCenter at hy
    rw [hk, metricVariance_dirac_dirac, sub_self, mul_zero, ENNReal.ofReal_zero,
      nonpos_iff_eq_zero, pow_eq_zero_iff two_ne_zero, edist_eq_zero] at hy
    exact hy
  -- the constants
  have hΔ : 0 < w₂ - w₁ := sub_pos.2 hlt
  set a := Real.sqrt (w₂ - w₁) with hadef
  have ha : 0 < a := Real.sqrt_pos.2 hΔ
  have ha_le : a * (10 * (C' + Ca)) ≤ D.ρ₀ := by
    have h' : w₂ - w₁ ≤ (D.ρ₀ / (10 * (C' + Ca))) ^ 2 := hδ.trans (min_le_right _ _)
    have h'' : a ≤ D.ρ₀ / (10 * (C' + Ca)) := by
      rw [hadef, ← Real.sqrt_sq (by positivity : 0 ≤ D.ρ₀ / (10 * (C' + Ca)))]
      exact Real.sqrt_le_sqrt h'
    exact (le_div_iff₀ (by positivity)).1 h''
  have hT : w₂ - w₁ ≤ c' * D.ρ₀ ^ 2 := hδ.trans (min_le_left _ _)
  set B₁ := riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) ((8 * Ca + 12 * C' + 1) * a)
    with hB₁def
  have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  -- the time distortion: short `g'_{w₂}`-distances from `p₁` stay in `B₁`
  have hLI' : ∀ q : L.domain, riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) q <
      ENNReal.ofReal (3 * C' * a) → q ∈ B₁ := by
    intro q hq
    have h' := hLI w₁ w₂ g₁ g₂ h p₁ (subset_closure p₁.2) (3 * C' * a)
      ((8 * Ca + 12 * C' + 1) * a) (by nlinarith) (by nlinarith) (by nlinarith) hK q hq
    exact h'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith))
  -- a tail of the diagonal subsequence along which `w₁`, `w₂` are embedded
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Φ.strictMono_d.tendsto_atTop.eventually
    (D.eventually_mem_times_some g₁.1 g₁.2.1)).and (Φ.strictMono_d.tendsto_atTop.eventually
    (D.eventually_mem_times_some g₂.1 g₂.2.1)))
  have hshift : Tendsto (fun n => n + N) atTop atTop := tendsto_add_atTop_nat N
  have hρ : StrictMono fun n => Φ.d (n + N) :=
    Φ.strictMono_d.comp fun a b hab => Nat.add_lt_add_right hab N
  have hc₁ : ∀ n, w₁ ∈ C.times (some (D.idx (Φ.d (n + N)))) := fun n => (hN (n + N) le_add_self).1
  have hc₂ : ∀ n, w₂ ∈ C.times (some (D.idx (Φ.d (n + N)))) := fun n => (hN (n + N) le_add_self).2
  -- approximants of `y₂`, and the convergence of their kernels at `w₁`
  obtain ⟨z, hz⟩ := D.exists_tendsto_embedding g₂ hρ hc₂ y₂
  have hx₁ := Φ.tendsto_point h₁ p₁ hshift hc₁
  have ha2 : (0 : ℝ≥0∞) < ENNReal.ofReal (a / 2) := ENNReal.ofReal_pos.2 (half_pos ha)
  have hkey : ∀ᶠ n in atTop, ∃ q : L.domain, D.slice (Φ.d (n + N)) g₂.1 q = z n ∧
      riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) q ≤ ENNReal.ofReal (2 * C' * a) := by
    filter_upwards [EMetric.tendsto_nhds.1 hx₁ _ ha2,
      D.eventually_wassersteinOnePrimal_kernel_le g₁ g₂ hlt hρ hc₂ z y₂ hz ha2,
      hρ.tendsto_atTop.eventually (D.eventually_quadratic_bounds g₂.1 hK (ε := 3 / 4)
        (by norm_num))] with n hn₁ hn₂ hn₃
    obtain ⟨hord, hleft, hH, hai⟩ := D.flow_facts (Φ.d (n + N))
    have hi := C.isometry_embedding none ⟨w₁, g₁.2.2.1⟩
    have hj := C.isometry_embedding (some (D.idx (Φ.d (n + N)))) ⟨w₁, hc₁ n⟩
    have hsq : Real.sqrt ((H : ℝ) * (w₂ - w₁)) = Real.sqrt H * a :=
      Real.sqrt_mul (NNReal.coe_nonneg H) _
    -- `W₁(δ_{x_n}, ν^n_{z_n; w₁}) ≤ √H a + a`, `x_n` the slice point of `p₁` at `w₁`
    have hHc := (P none).flow.wassersteinOnePrimal_le_of_isHCenter _ _ h hy
    have hW1 : wassersteinOnePrimal
        (Measure.dirac (D.slice (Φ.d (n + N)) g₁.1 p₁)).toProbabilityMeasure
        ((P (some (D.idx (Φ.d (n + N))))).flow.kernelProbability
          ⟨w₁, D.times_some (Φ.d (n + N)) g₁.1⟩ ⟨w₂, D.times_some (Φ.d (n + N)) g₂.1⟩ h (z n)) ≤
        ENNReal.ofReal (Real.sqrt H * a + a) := by
      rw [← wassersteinOnePrimal_map_eq_of_complete_source _ _ hj]
      refine ((wassersteinOnePrimal_map_triangle _
        (Measure.dirac (Φ.map w₁ h₁ p₁)).toProbabilityMeasure _ hj hi hj).trans
        (add_le_add le_rfl (wassersteinOnePrimal_map_triangle _
          ((P none).flow.kernelProbability ⟨w₁, D.times_none g₁.1⟩ ⟨w₂, D.times_none g₂.1⟩ h y₂)
          _ hi hi hj))).trans ?_
      refine (add_le_add ?_ (add_le_add ?_ ?_)).trans_eq
        (b := ENNReal.ofReal (a / 2) + (ENNReal.ofReal (Real.sqrt H * a) +
          ENNReal.ofReal (a / 2))) ?_
      · rw [map_dirac_toProbabilityMeasure hj.continuous.measurable,
          map_dirac_toProbabilityMeasure hi.continuous.measurable,
          wassersteinOnePrimal_dirac_dirac_of_borel]
        exact hn₁.le
      · rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ hi, ← hsq]
        exact hHc
      · rw [wassersteinOnePrimal_map_comm _ _ hi hj]
        exact hn₂ (hc₁ n)
      · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    -- an `H`-center of `z_n` is close to `x_n`, so `x_n` is an `H'`-center of `z_n`
    obtain ⟨y', hy'⟩ := MetricFlow.exists_isHCenter (P (some (D.idx (Φ.d (n + N))))).flow hH
      ⟨w₁, D.times_some (Φ.d (n + N)) g₁.1⟩ ⟨w₂, D.times_some (Φ.d (n + N)) g₂.1⟩ h (z n)
    have hy'W := (P (some (D.idx (Φ.d (n + N))))).flow.wassersteinOnePrimal_le_of_isHCenter
      _ _ h hy'
    have hed : edist (D.slice (Φ.d (n + N)) g₁.1 p₁) y' ≤
        ENNReal.ofReal ((2 * Real.sqrt H + 1) * Real.sqrt (w₂ - w₁)) := by
      rw [← wassersteinOnePrimal_dirac_dirac_of_borel]
      refine (wassersteinOnePrimal_triangle _
        ((P (some (D.idx (Φ.d (n + N))))).flow.kernelProbability
          ⟨w₁, D.times_some (Φ.d (n + N)) g₁.1⟩ ⟨w₂, D.times_some (Φ.d (n + N)) g₂.1⟩ h (z n))
          _).trans ?_
      rw [wassersteinOnePrimal_comm _ (Measure.dirac y').toProbabilityMeasure]
      refine (add_le_add hW1 hy'W).trans_eq ?_
      change ENNReal.ofReal (Real.sqrt H * a + a) +
        ENNReal.ofReal (Real.sqrt ((H : ℝ) * (w₂ - w₁))) = _
      rw [hsq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have hcenter : (P (some (D.idx (Φ.d (n + N))))).flow.IsHCenter H'
        ⟨w₁, D.times_some (Φ.d (n + N)) g₁.1⟩ ⟨w₂, D.times_some (Φ.d (n + N)) g₂.1⟩ h (z n)
        (D.slice (Φ.d (n + N)) g₁.1 p₁) :=
      MetricFlow.isHCenter_of_edist_le _ h hy' (by positivity) hed (by rw [hH'coe]; nlinarith)
    -- Proposition 9.16(b) at the chart point of `p₁`
    obtain ⟨zc, hzc, hzc₁, hzc₂, -⟩ := hb (P (some (D.idx (Φ.d (n + N))))).flow hord hleft
      (MetricFlow.IsHConcentrated.mono hH hHH') hai (D.chart (Φ.d (n + N)))
      (D.toCarrier (Φ.d (n + N)) p₁) ⟨w₁, D.times_some (Φ.d (n + N)) g₁.1⟩
      ⟨w₂, D.times_some (Φ.d (n + N)) g₂.1⟩
      (D.window_openTimes (Φ.d (n + N)) (Ioo_subset_Icc_self g₁.1)).1
      (D.window_openTimes (Φ.d (n + N)) (Ioo_subset_Icc_self g₂.1)).1 h
      (D.window_openTimes (Φ.d (n + N)) (Ioo_subset_Icc_self g₁.1)) hρ₀ hT
      (D.room (Φ.d (n + N)) w₂ g₂.1 p₁ (subset_closure p₁.2)).1
      (D.curvature (Φ.d (n + N)) p₁ (subset_closure p₁.2) w₁ g₁.1 w₂ g₂.1 h) (z n) hcenter
    -- the chart point lifts into the limit domain (`room`)
    obtain ⟨q, hq, hdq⟩ := (D.room (Φ.d (n + N)) w₂ g₂.1 p₁ (subset_closure p₁.2)).2 zc
      (hzc₁.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
    refine ⟨q, ?_, ?_⟩
    · change (D.chart (Φ.d (n + N))).slice
        ⟨w₂, (D.window_openTimes (Φ.d (n + N)) (Ioo_subset_Icc_self g₂.1)).1⟩
        (D.toCarrier (Φ.d (n + N)) q) = z n
      rw [hq]
      exact hzc
    have hpq : riemannianEDistOf (L.pullback (Φ.d (n + N)) (w₂ - τ (L.sub (Φ.d (n + N)))))
        (p₁ : L.domain) q ≤ ENNReal.ofReal (C' * a) := by
      rw [hdq]
      exact hzc₂
    -- the lower comparison on the `g'_{w₂}`-ball, which lies in `B₁`
    have hlow := riemannianEDistOf_le_of_metric_lower_on_ball (D.limitMetric w₂)
      (L.pullback (Φ.d (n + N)) (w₂ - τ (L.sub (Φ.d (n + N))))) (p₁ : L.domain) q (c := 1 / 2)
      (R := 5 / 2 * C' * a) (by norm_num) (fun y hy v => ?_) ?_
    · refine hlow.trans (ENNReal.ofReal_le_ofReal ?_)
      have h' := ENNReal.toReal_le_of_le_ofReal (by positivity) hpq
      rw [div_div_eq_mul_div, div_one]
      linarith
    · have hyB : y ∈ B₁ := hLI' y (hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
        (by positivity)).2 (by nlinarith)))
      have h' := (hn₃ y (subset_closure hyB) v).1
      norm_num at h' ⊢
      linarith
    · exact hpq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith))
  -- the preimages of the approximants stay in the compact closure of `B₁`
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hkey
  choose q hq using fun m => hN₀ (m + N₀) le_add_self
  have hqB : ∀ m, q m ∈ B₁ := fun m => hLI' _ ((hq m).2.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)))
  have hqK : ∀ m, q m ∈ closure B₁ := fun m => subset_closure (hqB m)
  obtain ⟨p₂, hp₂K, φ', hφ', hlim⟩ := hK.tendsto_subseq hqK
  refine ⟨⟨p₂, hKs hp₂K⟩, ?_, ?_⟩
  · -- the limit point is `y₂`
    have hidx : Tendsto (fun i => φ' i + N₀) atTop atTop :=
      (tendsto_add_atTop_nat N₀).comp hφ'.tendsto_atTop
    have hA := hz.comp hidx
    have hcont : Tendsto (fun i => C.embedding none ⟨w₂, g₂.2.2.1⟩
        (Φ.map w₂ h₂ ⟨q (φ' i), hKs (hqK _)⟩)) atTop
        (𝓝 (C.embedding none ⟨w₂, g₂.2.2.1⟩ (Φ.map w₂ h₂ ⟨p₂, hKs hp₂K⟩))) :=
      (((C.isometry_embedding none _).continuous.comp
        (Φ.isEmbedding w₂ h₂).continuous).tendsto _).comp (tendsto_subtype_rng.2 hlim)
    have hB : Tendsto (fun i => C.embedding (some (D.idx (Φ.d (φ' i + N₀ + N))))
        ⟨w₂, hc₂ (φ' i + N₀)⟩ (z (φ' i + N₀))) atTop
        (𝓝 (C.embedding none ⟨w₂, g₂.2.2.1⟩ (Φ.map w₂ h₂ ⟨p₂, hKs hp₂K⟩))) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [((tendsto_add_atTop_nat N).comp hidx).eventually
          (Φ.tendsto w₂ h₂ _ hKs hK (ε / 2) (half_pos hε)),
        Metric.tendsto_nhds.1 hcont (ε / 2) (half_pos hε)] with i hi₁ hi₂
      have h1 := hi₁ (hc₂ (φ' i + N₀)) (q (φ' i)) (hqK _)
      simp only [Function.comp_apply] at h1
      rw [(hq (φ' i)).1] at h1
      calc _ ≤ _ := dist_triangle _ (C.embedding none ⟨w₂, g₂.2.2.1⟩
            (Φ.map w₂ h₂ ⟨q (φ' i), hKs (hqK _)⟩)) _
        _ < ε / 2 + ε / 2 := add_lt_add h1 hi₂
        _ = ε := add_halves ε
    exact (C.isometry_embedding none _).injective (tendsto_nhds_unique hB hA)
  · -- the distance bound passes to the limit
    have hclosed : IsClosed {x : L.domain | riemannianEDistOf (D.limitMetric w₂)
        (p₁ : L.domain) x ≤ ENNReal.ofReal (2 * C' * a)} :=
      isClosed_le (continuous_riemannianEDist _ _) continuous_const
    have hp₂ := hclosed.mem_of_tendsto hlim (Eventually.of_forall fun i => (hq (φ' i)).2)
    exact hp₂.trans (ENNReal.ofReal_le_ofReal (by nlinarith))

open DifferentialGeometry.Geometry.Riemannian in
/-- **Claim 9.23.4(g)** (`Cl_chi_infty_basic_prop`(g), l.5647–5648; corrected domain, short time):
there are `C^* > 0` and `δ > 0` such that for all `t₁ ≤ t₂` in `Q` with `t₂ - t₁ ≤ δ` and every
`y'_1 ∈ M'` whose `g'_{t₁}`-ball `B(y'_1, C^* √(t₂ - t₁))` has compact closure contained in `M'`:
if `φ_{∞,t₁}(y'_1)` is an `H`-center of `y₂ ∈ X^∞_{t₂}`, then `y₂ = φ_{∞,t₂}(y'_2)` for some
`y'_2 ∈ M'` with `d_{g'_{t₂}}(y'_1, y'_2) ≤ C^* √(t₂ - t₁)`.
The constants depend only on the realization (`H`, `ρ₀`, the window); `δ` comes from `c(H')` of
Proposition 9.16(b) with `H' = (3 √H + 1)²` and from `ρ₀`. Proof: approximants of `y₂` (journal
Theorem 6.19), kernel convergence (Theorem 6.13(b), Claim 9.23.1), the slice point of `y'_1` as an
`H'`-center of the approximants (`MetricFlow.isHCenter_of_edist_le`), Proposition 9.16(b) at the
chart point of `y'_1`, the lift by `room`, the time distortion
`Realization.exists_riemannianEDistOf_le_of_riemannianEDistOf_lt`, compactness, and
`LimitMap.tendsto`. **C** (corrected domain; short time). Corollary of
`LimitMap.exists_map_eq_of_isHCenter_of_kernelSpeedLE`, with `Ca = kspeedConst H (4 (hi - lo)/ρ₀²)`:
`C^* = limitCentreConst H Ca`, `δ = limitCentreTime H Ca ρ₀`. -/
theorem LimitMap.exists_map_eq_of_isHCenter (Φ : LimitMap D) :
    ∃ Cs δ : ℝ, 0 < Cs ∧ 0 < δ ∧ ∀ w₁ (h₁ : w₁ ∈ Φ.Q) w₂ (h₂ : w₂ ∈ Φ.Q) (h : w₁ ≤ w₂),
      w₂ - w₁ ≤ δ → ∀ p₁ : D.space,
      IsCompact (closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (Cs * Real.sqrt (w₂ - w₁)))) →
      closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) (Cs * Real.sqrt (w₂ - w₁)))
        ⊆ D.space →
      ∀ y₂ : (P none).flow.Slice ⟨w₂, D.times_none (Φ.good w₂ h₂).1⟩,
        (P none).flow.IsHCenter H ⟨w₁, D.times_none (Φ.good w₁ h₁).1⟩
          ⟨w₂, D.times_none (Φ.good w₂ h₂).1⟩ h y₂ (Φ.map w₁ h₁ p₁) →
        ∃ p₂ : D.space, Φ.map w₂ h₂ p₂ = y₂ ∧
          riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) p₂ ≤
            ENNReal.ofReal (Cs * Real.sqrt (w₂ - w₁)) := by
  have hW := D.kernelSpeedLE_kspeedConst le_rfl
  have hCa := kspeedConst_pos.{u} H (4 * (D.hi - D.lo) / D.ρ₀ ^ 2)
  exact ⟨limitCentreConst.{u} H _, limitCentreTime.{u} H _ D.ρ₀, limitCentreConst_pos hCa.le,
    limitCentreTime_pos hCa.le D.ρ₀_pos, Φ.exists_map_eq_of_isHCenter_of_kernelSpeedLE hW hCa⟩

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
