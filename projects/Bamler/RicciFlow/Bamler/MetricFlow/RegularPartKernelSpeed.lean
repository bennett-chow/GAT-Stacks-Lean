/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartBarrierPairing
import RicciFlow.Bamler.MetricFlow.RegularChartIntrinsic
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin

/-!
# Lemma 9.19(a): the backward kernel of a regular point stays close to its worldline

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.19
(`Lem_HK_regular_weak`, TeX l.5193–5246), assertion (a): Proposition 9.16(a) with the constant
also depending on `n = dim x`. Blueprint bp919, checkpoint CP3, nodes A1 and A2.

## Statement (Lemma 9.19(a) as printed, in chart form; proof repairs F4)

Let `𝒳` be an `H`-concentrated, almost always intrinsic metric flow over a left-open interval
`I`, `r > 0`, `t₁ ≤ t₂` in `I`, and `x ∈ R_{t₂}` a regular point, `n := dim x` (C2: automatic,
since `P(x; …)` is only defined for `x ∈ R`). Assume `P := P(x; r, -(t₂ - t₁))` is unscathed
and `|Rm| ≤ r⁻²` on `P`. If `t₂ - t₁ ≤ A r²`, then `d_{W₁}(δ_{x(t₁)}, ν_{x;t₁}) ≤ C √(t₂ - t₁)`
with `C = C(H, A, n)` (finding F2: `C` depends on `n`, as the journal allows; this is the
statement as printed, not a correction). The repairs F4 (`t₁ = t₂`, `A < 1`) concern degenerate
cases of the proof, not the statement.

The chart form of the blueprint (§1.5) is used: `x = φ_{t₂}(p)` for a regular chart `φ` of
dimension `n`, `x(t₁) = φ_{t₁}(p)`, the chart ball `B_{g'_{t₂}}(p, r)` with compact closure in place
of the unscathed `P`, and `|Rm| ≤ r⁻²` on the chart parabolic neighbourhood. The constant is
fixed before the flow (`∃ C, ∀ F …`).

**Bridge to the paper's hypotheses (formalized since IC-64).** The paper's unscathed `P` makes the
open ball `B_{g_{t₂}}(x, r)` relatively compact in `R_{t₂}`, with its points surviving back to
`t₁`; it does not make the closure of a chart ball compact inside the chart. Given a regular
chart `φ` over `P`, with carrier `B_{g_{t₂}}(x, r)` and times containing `[t₁, t₂]`, apply the
theorem at radius `r/2`:
* the closure of `B_{g'_{t₂}}(p, r/2)` lies in the preimage of the closed ball of radius `r/2`,
  a compact subset of the carrier;
* `|Rm| ≤ r⁻² ≤ (r/2)⁻²` on the smaller parabolic neighbourhood;
* `t₂ - t₁ ≤ A r² = 4A (r/2)²`.

So the paper's form follows with the constant `C(H, 4A, n)`. A chart with these properties at
scale `r/2` exists with no K hypothesis:
`RegularChart.exists_kernelSpeedChart_of_unscathed_of_le_unconditional` (at the exact unscathed
window `T = t₂ - t₁`, as in the journal) and `…_of_unscathed_unconditional` (for `t₂ - T < t₁`),
in `ChartRealizationProofConsumers`, produce it at `(r/2, 4A)` directly from IC-64's
`unscathedChartRealizationK` (they do not assert the carrier `B_{g_{t₂}}(x, r)`; R-AIR13 A6).

**Unconditional.** Claim 9.19.1 (`RegularChart.exists_mul_measure_image_ball_le_initial`) is
unconditional: its pairing input is the integration lead's
`RegularChart.antitoneOn_integral_mul_of_locallyLipschitz` (IC-47), fed by the chart-Lipschitz
barrier (IC-44). So Lemma 9.19(a) has no unproved hypothesis.

## Proof

* `n = 0` (node Z0): the kernel is the Dirac mass at `φ_{t₁}(p)`
  (`RegularChart.kernel_eq_dirac_of_dim_eq_zero_of_isHConcentrated`). This is the only use of
  the left-openness of `I`: positive-dimensional chart times are left-accumulation times
  automatically (`RegularChart.isLeftAccumulationTime_of_dim_ne_zero`).
* `t₁ = t₂` (finding F4): `ν_{x;t₂} = δ_x`.
* `n ≥ 1`, `T := t₂ - t₁ > 0` (node A2, scale cases): with `ρ := min(r, √T)` and
  `A' := max(A, 1)` (finding F4), `T ≤ A' ρ²`, `ρ ≤ √T`, and the hypotheses descend from `r` to
  `ρ`. Claim 9.19.1 gives `0 < c₁ ≤ c₀ < 1/10` depending on `(n, A')`.
* Node A1 (mass step). Pick an intrinsic time `s ∈ (t₁, t₂)` (S3,
  `IsAlmostAlwaysIntrinsic.exists_seq_isIntrinsicAt_tendsto`; Theorem 8.2 is not needed, C3)
  so close to `t₂` that an `H`-center `z` of `x` at `s` is `φ_s(q)` with `q` near `p` (S5(i),
  `RegularChart.eventually_exists_slice_eq_of_isHCenter`) and `√(2 H (t₂ - s)) < c₁ρ`.
  Here `q` is chosen in `B_{g'_{t₂}}(p, ρ/2) ∩ B_{g'_{t₁}}(p, c₀ρ)`, a neighbourhood of `p`;
  the Claim is applied at the centre `q` rather than at `p`, so that no distance distortion
  (blueprint node D1) is needed: only `d_{g'_{t₁}}(p, q) < c₀ρ` enters at the end.
  By the Claim's containment, `B_{g'_s}(q, c₁ρ)` lies in the compact closure of
  `B_{g'_{t₂}}(p, ρ)`, so the chart intrinsic step at `s` (S6,
  `RegularChart.exists_slice_eq_riemannianEDistOf_eq_of_isIntrinsicAt`) gives
  `B(z, c₁ρ) ⊆ φ_s(B_{g'_s}(q, c₁ρ))`, of `ν_{x;s}`-mass `≥ 1/2` by the closed-ball `H`-center
  bound (F4, `one_sub_inv_le_kernel_closedBall_of_isHCenter`). The Claim and the `1`-Lipschitz
  slice map give `ν_{x;t₁}(B(φ_{t₁}(q), c₀ρ)) ≥ c₁/2`.
* Node A2. For an `H`-center `w` of `x` at `t₁`, `ν_{x;t₁}(B̄(w, √(4HT/c₁))) ≥ 1 - c₁/4`, so the
  two balls meet and `d(x(t₁), w) < 2c₀ρ + √(4HT/c₁)`. The `W₁` triangle inequality and
  `d_{W₁}(δ_w, ν_{x;t₁}) ≤ √(HT)` give the bound with `C = 2c₀ + √(4H/c₁) + √H`.

## Corollaries

* `RegularChart.exists_kernel_compl_ball_le_div` (Markov form):
  `ν_{x;t₁}(X_{t₁} ∖ B(x(t₁), D √(t₂ - t₁))) ≤ C / D` for `t₁ < t₂` and `D > 0`, with the same
  `C`, fixed before the flow; a ball of the slice distance `d_{t₁}`.
* `RegularChart.exists_kernel_image_ball_ge_one_sub` (mass concentration in chart images, below).

Both corollaries were requested for P-918; they are not used by the accepted Proposition 9.18
route (integration IC-38, `RegularPartDimensionBoundUnconditional`, which uses neither
Lemma 9.19 nor Proposition 9.17(c)); they are available for Lemma 9.19(b). The formalized
Lemma 9.19(b) (CP4) does not use them either: its step BB1 applies Chebyshev at the `H`-center.

## Not in this file

Lemma 9.19(b) and Proposition 9.16 are proved in later modules, all unconditional:
- Lemma 9.19(b) (checkpoint CP4: nodes P1, W0, W1, BB2–BB5, H1):
  `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated`
  (`RegularPartKernelSpeedBHeadline`); its node S7 is
  `RegularChart.chartBallsAgreeAt_of_regularBallsAgreeAt` (`RegularPartKernelSpeedBBridge`);
- Proposition 9.16(a):
  `RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated`
  (`RegularPartKernelSpeedBDimFree`);
- Proposition 9.16(b) and the bundled Proposition 9.16: `RegularPartKernelSpeedBProp916`.
-/

open Set Filter MeasureTheory Topology
open MeasureTheory.ProbabilityMeasure
open DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ}

section Mass

/-- Two sets of large mass for a probability measure meet: if `ε < m ≤ ν(S)` and
`1 - ε ≤ ν(T)` with `T` measurable, then `S ∩ T` is nonempty. -/
private theorem nonempty_inter_of_lt_of_le {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {S T : Set X} (hT : MeasurableSet T) {ε m : ℝ≥0∞} (hεm : ε < m)
    (hS : m ≤ ν S) (hTε : 1 - ε ≤ ν T) : (S ∩ T).Nonempty := by
  by_contra h
  have hST : S ⊆ Tᶜ := fun y hyS hyT => h ⟨y, hyS, hyT⟩
  have hle : ν S ≤ ε :=
    calc ν S ≤ ν Tᶜ := measure_mono hST
      _ = 1 - ν T := prob_compl_eq_one_sub hT
      _ ≤ 1 - (1 - ε) := tsub_le_tsub_left hTε 1
      _ ≤ ε := tsub_tsub_le
  exact absurd (hεm.trans_le hS) (not_lt.2 hle)

/-- **Half the mass near an `H`-center.** If `z ∈ X_s` is an `H`-center of `x ∈ X_t` and
`√(2 H (t - s)) < r`, then `ν_{x;s}(B(z, r)) ≥ 1/2` (from the closed-ball bound, which also
covers `H (t - s) = 0`). -/
private theorem ofReal_half_le_kernel_ball_of_isHCenter (F : MetricFlow.{u} I) {H : ℝ≥0}
    {s t : I} (hst : s ≤ t) {x : F.Slice t} {z : F.Slice s} (hz : F.IsHCenter H s t hst x z)
    {r : ℝ} (hr : Real.sqrt (2 * ((H : ℝ) * ((t : ℝ) - s))) < r) :
    ENNReal.ofReal (1 / 2) ≤ F.kernel s t hst x (Metric.ball z r) := by
  have h := F.one_sub_inv_le_kernel_closedBall_of_isHCenter s t hst hz two_pos
  have h2 : (1 : ℝ≥0∞) - (ENNReal.ofReal 2)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  rw [h2] at h
  exact h.trans (measure_mono (Metric.closedBall_subset_ball hr))

/-- At equal times the backward kernel is the Dirac mass, so its `W₁` distance to the Dirac mass
at the point vanishes. -/
private theorem wassersteinOnePrimal_dirac_kernelProbability_self (F : MetricFlow.{u} I) (t : I)
    (h : t ≤ t) (x : F.Slice t) :
    wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure (F.kernelProbability t t h x) =
      0 := by
  have hk : F.kernelProbability t t h x = (Measure.dirac x).toProbabilityMeasure := by
    apply Subtype.ext
    change F.kernel t t h x = Measure.dirac x
    rw [F.kernel_refl, ProbabilityTheory.Kernel.id_apply]
  rw [hk, wassersteinOnePrimal_dirac_dirac_of_borel, edist_self]

end Mass

/-- **Lemma 9.19(a)** (Bamler, Inventiones 2023, `Lem_HK_regular_weak`, assertion (a), TeX
l.5193–5246; Proposition 9.16(a) with `C` depending also on `n = dim x`): Lemma 9.19(a) as
printed, in the chart form of blueprint bp919; the proof repairs F4 (`t₁ = t₂`, `A < 1`).
Lemma 9.19(a), unconditional, as Claim 9.19.1
(`RegularChart.exists_mul_measure_image_ball_le_initial`) is: its pairing input is the
integration lead's `RegularChart.antitoneOn_integral_mul_of_locallyLipschitz` (IC-47), fed by
the chart-Lipschitz barrier (IC-44).

For `n`, `H` and `A` there is `C = C(H, A, n) > 0` with the following property. Let `𝒳` be an
`H`-concentrated, almost always intrinsic metric flow over a left-open interval `I`, and `φ` a
regular chart of dimension `n`. Let `t₁ ≤ t₂` be times of `I` in the chart interval, `r > 0`
with `t₂ - t₁ ≤ A r²`, the closure of `B_{g_{t₂}}(p, r)` compact and `|Rm| ≤ r⁻²` on
`P(p; r, -(t₂ - t₁))`. Then, for
`x := φ_{t₂}(p)` and `x(t₁) := φ_{t₁}(p)`,
`d_{W₁}^{𝒳_{t₁}}(δ_{x(t₁)}, ν_{x;t₁}) ≤ C √(t₂ - t₁)`.

See the module docstring for the proof, and for the bridge from the paper's unscathed `P` to the
chart hypotheses (radius `r/2`, constant `C(H, 4A, n)`). -/
theorem RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt (n : ℕ) (H : ℝ≥0)
    (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
      F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
      ∀ (φ : F.RegularChart), φ.dim = n →
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ ≤ t₂) {r : ℝ}, 0 < r → (t₂ : ℝ) - t₁ ≤ A * r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        wassersteinOnePrimal (Measure.dirac (φ.slice ⟨t₁, h₁⟩ p)).toProbabilityMeasure
            (F.kernelProbability t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p)) ≤
          ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) := by
  by_cases hn : n = 0
  · -- `n = 0` (Z0): the kernel is a Dirac mass along the chart
    refine ⟨1, one_pos, ?_⟩
    intro I F hI hIl hH _ φ hdim p t₁ t₂ h₁ h₂ h₁₂ r _ _ _ _
    have hacc : IsLeftAccumulationTime I t₁ := by
      obtain ⟨s, hs, hst⟩ := hIl t₁ t₁.2
      exact isLeftAccumulationTime_of_ordConnected hI t₁ ⟨⟨s, hs⟩, hst⟩
    have hk : F.kernelProbability t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p) =
        (Measure.dirac (φ.slice ⟨t₁, h₁⟩ p)).toProbabilityMeasure :=
      Subtype.ext (φ.kernel_eq_dirac_of_dim_eq_zero_of_isHConcentrated hH (hdim.trans hn) h₁ h₂
        hacc h₁₂ p)
    rw [hk, wassersteinOnePrimal_dirac_dirac_of_borel, edist_self]
    exact zero_le
  obtain ⟨c₀, c₁, hc₁, hc₁₀, -, hclaim⟩ :=
    RegularChart.exists_mul_measure_image_ball_le_initial n hn (max A 1)
  have hc₀ : 0 < c₀ := hc₁.trans_le hc₁₀
  refine ⟨2 * c₀ + Real.sqrt (4 / c₁ * H) + Real.sqrt H, by positivity, ?_⟩
  intro I F hI _ hH hai φ hdim p t₁ t₂ h₁ h₂ h₁₂ r hr hT hcpt hcurv
  rcases eq_or_lt_of_le h₁₂ with h | hlt
  · -- `t₁ = t₂` (F4)
    subst h
    exact (wassersteinOnePrimal_dirac_kernelProbability_self F t₁ h₁₂ _).le.trans zero_le
  have hlt' : (t₁ : ℝ) < t₂ := hlt
  have hTpos : 0 < (t₂ : ℝ) - t₁ := sub_pos.2 hlt'
  -- the scale `ρ = min(r, √(t₂ - t₁))` (A2, scale cases)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min r (Real.sqrt ((t₂ : ℝ) - t₁)) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρdef]
    exact lt_min hr (Real.sqrt_pos.2 hTpos)
  have hρr : ρ ≤ r := by
    rw [hρdef]
    exact min_le_left _ _
  have hρT : ρ ≤ Real.sqrt ((t₂ : ℝ) - t₁) := by
    rw [hρdef]
    exact min_le_right _ _
  have hTρ : (t₂ : ℝ) - t₁ ≤ max A 1 * ρ ^ 2 := by
    rcases le_total r (Real.sqrt ((t₂ : ℝ) - t₁)) with h | h
    · rw [hρdef, min_eq_left h]
      exact hT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r))
    · rw [hρdef, min_eq_right h, Real.sq_sqrt hTpos.le]
      exact le_mul_of_one_le_left hTpos.le (le_max_right A 1)
  have hballρ : ∀ y, riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal ρ →
      riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r := fun y hy =>
    hy.trans_le (ENNReal.ofReal_le_ofReal hρr)
  have hcptρ : IsCompact
      (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal ρ}) :=
    hcpt.of_isClosed_subset isClosed_closure (closure_mono hballρ)
  have hcurvρ : ∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ ρ (-((t₂ : ℝ) - t₁)),
      CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (ρ ^ 2)⁻¹ := fun z hz =>
    (hcurv z (Set.mem_prod.2 ⟨hz.1, hballρ _ hz.2⟩)).trans
      (inv_anti₀ (pow_pos hρ 2) (pow_le_pow_left₀ hρ.le hρr 2))
  -- Claim 9.19.1 for the backward kernels of `x = φ_{t₂}(p)`
  have hJ : Ico (t₁ : ℝ) t₂ ⊆ I := fun s hs => hI.out t₁.2 t₂.2 (Ico_subset_Icc_self hs)
  have hcl := hclaim F φ hdim p h₁ h₂ h₁₂ hρ hTρ hcptρ hcurvρ hJ
    (kernelFlowFrom F t₂ (φ.slice ⟨t₂, h₂⟩ p) hJ fun s hs => hs.2.le)
  -- an intrinsic time `s` close to `t₂` and an `H`-center `φ_s(q)` of `x` there (S3, S5(i))
  obtain ⟨s, hs₂, hsint, hslim⟩ :=
    hai.exists_seq_isIntrinsicAt_tendsto hI (t := t₂) ⟨t₁, t₁.2, hlt'⟩
  have hsle : ∀ i, s i ≤ t₂ := fun i => (hs₂ i).le
  choose z hz using fun i => F.exists_isHCenter hH (s i) t₂ (hsle i) (φ.slice ⟨t₂, h₂⟩ p)
  have hU : {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal (ρ / 2)} ∩
      {y | riemannianEDistOf (φ.metric t₁) p y < ENNReal.ofReal (c₀ * ρ)} ∈ 𝓝 p := by
    have hc : ∀ t : ℝ, Continuous fun y => riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p y :=
      fun t => Geometry.Riemannian.continuous_riemannianEDist (φ.metric t) p
    refine inter_mem ((isOpen_lt (hc _) continuous_const).mem_nhds ?_)
      ((isOpen_lt (hc _) continuous_const).mem_nhds ?_)
    · simp only [mem_ofPred_eq, riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 (half_pos hρ)
    · simp only [mem_ofPred_eq, riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 (mul_pos hc₀ hρ)
  have hev₁ := φ.eventually_exists_slice_eq_of_isHCenter h₂ hU hsle hslim hz
  have hev₂ : ∀ᶠ i in atTop, (t₁ : ℝ) < s i := hslim.eventually (lt_mem_nhds hlt')
  have hev₃ : ∀ᶠ i in atTop, Real.sqrt (2 * ((H : ℝ) * ((t₂ : ℝ) - s i))) < c₁ * ρ := by
    have h := (((tendsto_const_nhds (x := (t₂ : ℝ))).sub hslim).const_mul (H : ℝ)).const_mul
      (2 : ℝ) |>.sqrt
    rw [sub_self, mul_zero, mul_zero, Real.sqrt_zero] at h
    exact h.eventually (Iio_mem_nhds (mul_pos hc₁ hρ))
  obtain ⟨i, ⟨hi, q, hqU, hqz⟩, hit₁, hiH⟩ := (hev₁.and (hev₂.and hev₃)).exists
  have hsIco : (s i : ℝ) ∈ Ico (t₁ : ℝ) t₂ := ⟨hit₁.le, hs₂ i⟩
  have hpq₂ : riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal (ρ / 2) := hqU.1
  have hpq₁ : riemannianEDistOf (φ.metric t₁) p q < ENNReal.ofReal (c₀ * ρ) := hqU.2
  obtain ⟨hcont, hmass⟩ := hcl q hpq₂
  -- the chart ball `B_{g_s}(q, c₁ρ)` lies in the compact closure of `B_{g_{t₂}}(p, ρ)`
  have hsub : riemannianBallOf (φ.metric (s i)) q (c₁ * ρ) ⊆
      closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal ρ} := by
    intro y hy
    refine subset_closure ?_
    have hy' : riemannianEDistOf (φ.metric (s i)) q y < ENNReal.ofReal (c₁ * ρ) := hy
    have h₀ : riemannianEDistOf (φ.metric (s i)) q y < ENNReal.ofReal (c₀ * ρ) :=
      hy'.trans_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc₁₀ hρ.le))
    have h₁₀ : riemannianEDistOf (φ.metric t₂) q y < ENNReal.ofReal (ρ / 10) :=
      hcont (s i) (Ico_subset_Icc_self hsIco) h₀
    change riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal ρ
    calc riemannianEDistOf (φ.metric t₂) p y
        ≤ riemannianEDistOf (φ.metric t₂) p q + riemannianEDistOf (φ.metric t₂) q y :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 10) := ENNReal.add_lt_add hpq₂ h₁₀
      _ = ENNReal.ofReal (ρ / 2 + ρ / 10) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal (by linarith)
  -- the chart intrinsic step at `s` (S6): `B(z, c₁ρ) ⊆ φ_s(B_{g_s}(q, c₁ρ))`
  have hacc : IsLeftAccumulationTime I (s i) :=
    φ.isLeftAccumulationTime_of_dim_ne_zero (by rw [hdim]; exact hn) hi q
  have hball : Metric.ball (z i) (c₁ * ρ) ⊆
      φ.slice ⟨s i, hi⟩ '' riemannianBallOf (φ.metric (s i)) q (c₁ * ρ) := by
    intro y hy
    rw [Metric.mem_ball, dist_comm, ← edist_lt_ofReal, ← hqz] at hy
    obtain ⟨q', hq', hd⟩ := φ.exists_slice_eq_riemannianEDistOf_eq_of_isIntrinsicAt hi hacc
      (hsint i) hcptρ hsub hy
    exact ⟨q', show riemannianEDistOf (φ.metric (s i)) q q' < ENNReal.ofReal (c₁ * ρ) from
      hd ▸ hy, hq'⟩
  -- the mass step (A1): `ν_{x;t₁}(B(φ_{t₁}(q), c₀ρ)) ≥ c₁ / 2`
  have hhalf : ENNReal.ofReal (1 / 2) ≤
      F.kernel (s i) t₂ (hsle i) (φ.slice ⟨t₂, h₂⟩ p)
        (φ.slice ⟨s i, hi⟩ '' riemannianBallOf (φ.metric (s i)) q (c₁ * ρ)) :=
    (ofReal_half_le_kernel_ball_of_isHCenter F (hsle i) (hz i) hiH).trans (measure_mono hball)
  have hsub₁ : φ.slice ⟨t₁, h₁⟩ ''
      {y | riemannianEDistOf (φ.metric t₁) q y < ENNReal.ofReal (c₀ * ρ)} ⊆
        Metric.ball (φ.slice ⟨t₁, h₁⟩ q) (c₀ * ρ) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_ball, dist_comm, ← edist_lt_ofReal]
    exact (φ.edist_slice_le_riemannianEDistOf _ q y).trans_lt hy
  have hm₁ : ENNReal.ofReal c₁ * ENNReal.ofReal (1 / 2) ≤
      F.kernel t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p) (Metric.ball (φ.slice ⟨t₁, h₁⟩ q) (c₀ * ρ)) :=
    ((mul_le_mul_right hhalf _).trans (hmass (s i) hsIco)).trans (measure_mono hsub₁)
  -- an `H`-center `w` of `x` at `t₁` and the meeting point `y` (A2)
  obtain ⟨w, hw⟩ := F.exists_isHCenter hH t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p)
  have hcb := F.one_sub_inv_le_kernel_closedBall_of_isHCenter t₁ t₂ h₁₂ hw
    (A := 4 / c₁) (by positivity)
  have hεm : (ENNReal.ofReal (4 / c₁))⁻¹ < ENNReal.ofReal c₁ * ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_inv_of_pos (x := 4 / c₁) (by positivity),
      ← ENNReal.ofReal_mul hc₁.le, inv_div, ENNReal.ofReal_lt_ofReal_iff']
    constructor <;> linarith
  obtain ⟨y, hy₁, hy₂⟩ := nonempty_inter_of_lt_of_le _ measurableSet_closedBall hεm hm₁ hcb
  rw [Metric.mem_ball] at hy₁
  rw [Metric.mem_closedBall] at hy₂
  have hxq : dist (φ.slice ⟨t₁, h₁⟩ p) (φ.slice ⟨t₁, h₁⟩ q) < c₀ * ρ := by
    rw [← edist_lt_ofReal]
    exact (φ.edist_slice_le_riemannianEDistOf _ p q).trans_lt hpq₁
  have hxw : dist (φ.slice ⟨t₁, h₁⟩ p) w ≤
      2 * c₀ * ρ + Real.sqrt (4 / c₁ * ((H : ℝ) * ((t₂ : ℝ) - t₁))) := by
    have h4 := dist_triangle4 (φ.slice ⟨t₁, h₁⟩ p) (φ.slice ⟨t₁, h₁⟩ q) y w
    rw [dist_comm (φ.slice ⟨t₁, h₁⟩ q) y] at h4
    linarith
  -- the `W₁` triangle inequality
  have h4H : 0 ≤ 4 / c₁ * (H : ℝ) := by positivity
  have e₁ : Real.sqrt (4 / c₁ * ((H : ℝ) * ((t₂ : ℝ) - t₁))) =
      Real.sqrt (4 / c₁ * H) * Real.sqrt ((t₂ : ℝ) - t₁) := by
    rw [← mul_assoc, Real.sqrt_mul h4H]
  have e₂ : Real.sqrt ((H : ℝ) * ((t₂ : ℝ) - t₁)) =
      Real.sqrt H * Real.sqrt ((t₂ : ℝ) - t₁) := Real.sqrt_mul H.2 _
  have hfin : dist (φ.slice ⟨t₁, h₁⟩ p) w + Real.sqrt ((H : ℝ) * ((t₂ : ℝ) - t₁)) ≤
      (2 * c₀ + Real.sqrt (4 / c₁ * H) + Real.sqrt H) * Real.sqrt ((t₂ : ℝ) - t₁) := by
    have hcρ : 2 * c₀ * ρ ≤ 2 * c₀ * Real.sqrt ((t₂ : ℝ) - t₁) :=
      mul_le_mul_of_nonneg_left hρT (by positivity)
    rw [e₂]
    rw [e₁] at hxw
    linarith
  calc wassersteinOnePrimal (Measure.dirac (φ.slice ⟨t₁, h₁⟩ p)).toProbabilityMeasure
        (F.kernelProbability t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p))
      ≤ wassersteinOnePrimal (Measure.dirac (φ.slice ⟨t₁, h₁⟩ p)).toProbabilityMeasure
          (Measure.dirac w).toProbabilityMeasure +
        wassersteinOnePrimal (Measure.dirac w).toProbabilityMeasure
          (F.kernelProbability t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p)) :=
        wassersteinOnePrimal_triangle _ _ _
    _ ≤ ENNReal.ofReal (dist (φ.slice ⟨t₁, h₁⟩ p) w) +
          ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t₂ : ℝ) - t₁))) := by
        rw [wassersteinOnePrimal_dirac_dirac_of_borel, edist_dist]
        exact add_le_add le_rfl (F.wassersteinOnePrimal_le_of_isHCenter t₁ t₂ h₁₂ hw)
    _ = ENNReal.ofReal
          (dist (φ.slice ⟨t₁, h₁⟩ p) w + Real.sqrt ((H : ℝ) * ((t₂ : ℝ) - t₁))) :=
        (ENNReal.ofReal_add dist_nonneg (Real.sqrt_nonneg _)).symm
    _ ≤ ENNReal.ofReal
          ((2 * c₀ + Real.sqrt (4 / c₁ * H) + Real.sqrt H) * Real.sqrt ((t₂ : ℝ) - t₁)) :=
        ENNReal.ofReal_le_ofReal hfin

/-- **Markov form of Lemma 9.19(a)** (requested for P-918; not used by the accepted
Proposition 9.18 route; available for Lemma 9.19(b)). For `n`, `H` and `A` there is
`C = C(H, A, n) > 0`, fixed before the flow, with the following property. Under the hypotheses
of `RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt` with `t₁ < t₂`, for
every `D > 0`,
`ν_{x;t₁}(X_{t₁} ∖ B(x(t₁), D √(t₂ - t₁))) ≤ C / D`, where `x = φ_{t₂}(p)` and
`x(t₁) = φ_{t₁}(p)`.

The ball is a ball of the slice distance `d_{t₁}`, at the single time `t₁`; this is not the
chart-image form `RegularChart.exists_kernel_image_ball_ge_one_sub`. Proof: the `W₁` distance
from `δ_{x(t₁)}` is the first moment `∫ d(x(t₁), ·) dν_{x;t₁}` (`wassersteinOnePrimal_dirac`),
so Lemma 9.19(a) and Markov's inequality give the bound. Adapted from the consumer
`rair3_kernel_compl_ball_le` of the review R-AIR3. -/
theorem RegularChart.exists_kernel_compl_ball_le_div (n : ℕ) (H : ℝ≥0) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
      F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
      ∀ (φ : F.RegularChart), φ.dim = n →
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ < t₂) {r : ℝ}, 0 < r → (t₂ : ℝ) - t₁ ≤ A * r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        ∀ {D : ℝ}, 0 < D →
          F.kernel t₁ t₂ h₁₂.le (φ.slice ⟨t₂, h₂⟩ p)
              (Metric.ball (φ.slice ⟨t₁, h₁⟩ p) (D * Real.sqrt ((t₂ : ℝ) - t₁)))ᶜ ≤
            ENNReal.ofReal (C / D) := by
  obtain ⟨C, hC, hW⟩ := RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt.{u}
    n H A
  refine ⟨C, hC, ?_⟩
  intro I F hI hIl hH hai φ hdim p t₁ t₂ h₁ h₂ h₁₂ r hr hT hcpt hcurv D hD
  have hW' := hW F hI hIl hH hai φ hdim p t₁ t₂ h₁ h₂ h₁₂.le hr hT hcpt hcurv
  rw [wassersteinOnePrimal_dirac] at hW'
  have hs : 0 < Real.sqrt ((t₂ : ℝ) - t₁) := Real.sqrt_pos.2 (sub_pos.2 h₁₂)
  set x := φ.slice ⟨t₁, h₁⟩ p
  set ν := F.kernel t₁ t₂ h₁₂.le (φ.slice ⟨t₂, h₂⟩ p)
  change ∫⁻ y, edist x y ∂ν ≤ _ at hW'
  set ε := D * Real.sqrt ((t₂ : ℝ) - t₁)
  have hε : 0 < ε := mul_pos hD hs
  have hsub : (Metric.ball x ε)ᶜ ⊆ {y | ENNReal.ofReal ε ≤ edist x y} := by
    intro y hy
    simp only [mem_compl_iff, Metric.mem_ball, not_lt] at hy
    rw [mem_ofPred_eq, edist_dist, dist_comm]
    exact ENNReal.ofReal_le_ofReal hy
  have hmk := mul_meas_ge_le_lintegral₀ (μ := ν) (f := fun y => edist x y)
    (continuous_const.edist continuous_id).measurable.aemeasurable (ENNReal.ofReal ε)
  have hsplit : ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) =
      ENNReal.ofReal ε * ENNReal.ofReal (C / D) := by
    rw [← ENNReal.ofReal_mul hε.le]
    congr 1
    simp only [ε]
    field_simp
  have key :
      ENNReal.ofReal ε * ν (Metric.ball x ε)ᶜ ≤ ENNReal.ofReal ε * ENNReal.ofReal (C / D) :=
    calc ENNReal.ofReal ε * ν (Metric.ball x ε)ᶜ
        ≤ ENNReal.ofReal ε * ν {y | ENNReal.ofReal ε ≤ edist x y} := by gcongr
      _ ≤ ∫⁻ y, edist x y ∂ν := hmk
      _ ≤ _ := hW'
      _ = _ := hsplit
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top).1 key

/-!
## Mass concentration near the worldline (corollary of Lemma 9.19(a))

Requested for P-918; not used by the accepted Proposition 9.18 route; available for
Lemma 9.19(b).

`RegularChart.exists_kernel_image_ball_ge_one_sub`: for every `ε > 0` there is `D = D(H, n, ε)`
such that `ν_{x;s}(φ_s(B_{g'_s}(p, D √(t - s)))) ≥ 1 - ε` for every chart time `s` in a
chart-dependent window `(t - τ₀, t)`, where `x = φ_t(p)`. It combines Lemma 9.19(a) (with
`A = 1`) and Markov's inequality with the inclusion of metric balls in chart balls at **every**
chart time `s`, intrinsic or not, proved from the chart intrinsic step at nearby intrinsic
times (S3, S5, S6) and the containment of Claim 9.19.1. No ball-agreement hypothesis
(`RegularBallsAgree`, Proposition 9.17(c)) is used; the statement is unconditional.
-/

section MassConcentration

/-- **Markov's inequality for `W₁` against a Dirac mass.** If `d_{W₁}(δ_x, ν) ≤ ε R` with `R > 0`,
then `ν(B(x, R)) ≥ 1 - ε`: the transport distance from `δ_x` is the first moment
`∫ d(x, ·) dν`. -/
private theorem one_sub_ofReal_le_measure_ball_of_wassersteinOnePrimal_le {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (x : X) (ν : ProbabilityMeasure X) {ε R : ℝ} (hR : 0 < R)
    (hW : wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure ν ≤
      ENNReal.ofReal (ε * R)) :
    1 - ENNReal.ofReal ε ≤ (ν : Measure X) (Metric.ball x R) := by
  have hR' : ENNReal.ofReal R ≠ 0 := (ENNReal.ofReal_pos.2 hR).ne'
  have hc : (ν : Measure X) (Metric.ball x R)ᶜ ≤ ENNReal.ofReal ε := by
    have hsub : (Metric.ball x R)ᶜ ⊆ {y | ENNReal.ofReal R ≤ edist x y} := by
      intro y hy
      rw [mem_compl_iff, Metric.mem_ball, not_lt, dist_comm] at hy
      rw [mem_ofPred_eq, edist_dist]
      exact ENNReal.ofReal_le_ofReal hy
    calc (ν : Measure X) (Metric.ball x R)ᶜ
        ≤ (ν : Measure X) {y | ENNReal.ofReal R ≤ edist x y} := measure_mono hsub
      _ ≤ (∫⁻ y, edist x y ∂(ν : Measure X)) / ENNReal.ofReal R :=
          meas_ge_le_lintegral_div (continuous_const.edist continuous_id).measurable.aemeasurable
            hR' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (ε * R) / ENNReal.ofReal R := by
          rw [← wassersteinOnePrimal_dirac]
          exact ENNReal.div_le_div_right hW _
      _ = ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_mul' hR.le, ENNReal.mul_div_cancel_right hR' ENNReal.ofReal_ne_top]
  have h := prob_compl_eq_one_sub (μ := (ν : Measure X))
    (measurableSet_ball (x := x) (ε := R)).compl
  rw [compl_compl] at h
  rw [h]
  exact tsub_le_tsub_left hc 1

/-- **Metric balls lie in chart balls at every chart time.** Let `s` be a time of a regular chart
`φ` of positive dimension with `[a, s]` in the relative interior of the chart interval, the chart
ball `B_{g'_s}(p, σ)` relatively compact, and suppose the chart metrics on `[a, s]` satisfy the
containment of Claim 9.19.1: `B_{g'_τ}(q, cσ) ⊆ B_{g'_s}(q, σ/10)` for `q ∈ B_{g'_s}(p, σ/2)`.
Then every `y ∈ X_s` with `d_s(φ_s(p), y) < cσ/2` lies in `φ_s(B_{g'_s}(p, σ))`.

The time `s` need not be intrinsic. Take intrinsic times `s_i ↗ s` and `H`-centers `z_i`, `w_i`
of `φ_s(p)` and `y` at `s_i`: eventually `z_i = φ_{s_i}(q_i)` with `q_i` near `p` (S5(i)) and
`d_{s_i}(z_i, w_i) < cσ`, so the chart intrinsic step at `s_i` (S6) gives
`w_i = φ_{s_i}(q'_i)` with `d_{g'_s}(p, q'_i) ≤ σ/2`. If `y` were not `φ_s(q')` for a point `q'`
of the compact ball `d_{g'_s}(p, ·) ≤ σ/2`, the `H`-centers `w_i` of `y` would eventually avoid
its images (S5(ii)). -/
private theorem mem_image_ball_of_edist_lt (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    (φ : F.RegularChart) (hn : φ.dim ≠ 0) (p : φ.Carrier) {s : I} (hs : (s : ℝ) ∈ φ.times)
    {a : ℝ} (has : a < s) (hab : Icc a (s : ℝ) ⊆ φ.openTimes) {c σ : ℝ} (hc : 0 < c)
    (hσ : 0 < σ)
    (hcpt : IsCompact (closure {y | riemannianEDistOf (φ.metric s) p y < ENNReal.ofReal σ}))
    (hcont : ∀ q, riemannianEDistOf (φ.metric s) p q < ENNReal.ofReal (σ / 2) →
      ∀ τ ∈ Icc a (s : ℝ),
        {y | riemannianEDistOf (φ.metric τ) q y < ENNReal.ofReal (c * σ)} ⊆
          {y | riemannianEDistOf (φ.metric s) q y < ENNReal.ofReal (σ / 10)})
    {y : F.Slice s} (hy : edist (φ.slice ⟨s, hs⟩ p) y < ENNReal.ofReal (c * σ / 2)) :
    y ∈ φ.slice ⟨s, hs⟩ '' riemannianBallOf (φ.metric s) p σ := by
  by_contra hne
  -- the compact chart set `K' = {q | d_{g'_s}(p, q) ≤ σ/2}`
  set K' : Set φ.Carrier :=
    {q | riemannianEDistOf (φ.metric s) p q ≤ ENNReal.ofReal (σ / 2)}
  have hK'B : K' ⊆ {q | riemannianEDistOf (φ.metric s) p q < ENNReal.ofReal σ} :=
    fun q hq => lt_of_le_of_lt hq ((ENNReal.ofReal_lt_ofReal_iff hσ).2 (half_lt_self hσ))
  have hK'c : IsCompact K' :=
    hcpt.of_isClosed_subset
      (isClosed_le (Geometry.Riemannian.continuous_riemannianEDist (φ.metric s) p)
        continuous_const) (hK'B.trans subset_closure)
  have hyK' : ∀ (ht : (s : ℝ) ∈ Icc a (s : ℝ)), ∀ q ∈ K', φ.slice ⟨s, (hab ht).1⟩ q ≠ y :=
    fun _ q hq hqy => hne ⟨q, hK'B hq, hqy⟩
  -- intrinsic times `s_i ↗ s` (S3) and `H`-centers of `φ_s(p)` and `y` there
  obtain ⟨sn, hsn, hsint, hslim⟩ := hai.exists_seq_isIntrinsicAt_tendsto hI (t := s)
    ⟨a, φ.times_subset (hab ⟨le_rfl, has.le⟩).1, has⟩
  have hsle : ∀ i, sn i ≤ s := fun i => (hsn i).le
  choose z hz using fun i => F.exists_isHCenter hH (sn i) s (hsle i) (φ.slice ⟨s, hs⟩ p)
  choose w hw using fun i => F.exists_isHCenter hH (sn i) s (hsle i) y
  have hU : {q | riemannianEDistOf (φ.metric s) p q < ENNReal.ofReal (σ / 4)} ∈ 𝓝 p := by
    refine (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist (φ.metric s) p)
      continuous_const).mem_nhds ?_
    change riemannianEDistOf (φ.metric s) p p < ENNReal.ofReal (σ / 4)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by positivity)
  have hev₁ := φ.eventually_exists_slice_eq_of_isHCenter hs hU hsle hslim hz
  have hev₂ : ∀ᶠ i in atTop, a < (sn i : ℝ) := hslim.eventually (lt_mem_nhds has)
  have hev₃ : ∀ᶠ i in atTop, Real.sqrt ((H : ℝ) * ((s : ℝ) - sn i)) < c * σ / 4 := by
    have h := (((tendsto_const_nhds (x := (s : ℝ))).sub hslim).const_mul (H : ℝ)).sqrt
    rw [sub_self, mul_zero, Real.sqrt_zero] at h
    exact h.eventually (Iio_mem_nhds (by positivity))
  have hev₄ := RegularChart.eventually_forall_slice_ne_of_isHCenter φ hK'c hab hyK' hsle hslim hw
  obtain ⟨i, ⟨hi, q, hqU, hqz⟩, hia, hiH, hne'⟩ := (hev₁.and (hev₂.and (hev₃.and hev₄))).exists
  have hiab : (sn i : ℝ) ∈ Icc a (s : ℝ) := ⟨hia.le, (hsn i).le⟩
  have hq : riemannianEDistOf (φ.metric s) p q < ENNReal.ofReal (σ / 2) :=
    hqU.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  -- `d_{s_i}(z_i, w_i) < cσ`
  have hzw : edist (z i) (w i) < ENNReal.ofReal (c * σ) := by
    refine (edist_le_edist_add_of_isHCenter (hsle i) (hz i) (hw i)).trans_lt ?_
    have h2 : 2 * ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((s : ℝ) - sn i))) ≤
        ENNReal.ofReal (c * σ / 2) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc edist (φ.slice ⟨s, hs⟩ p) y +
          2 * ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((s : ℝ) - sn i)))
        < ENNReal.ofReal (c * σ / 2) + ENNReal.ofReal (c * σ / 2) :=
          ENNReal.add_lt_add_of_lt_of_le (h2.trans_lt ENNReal.ofReal_lt_top).ne hy h2
      _ = ENNReal.ofReal (c * σ) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  -- the chart intrinsic step at `s_i` (S6)
  have hsub : riemannianBallOf (φ.metric (sn i)) q (c * σ) ⊆
      closure {y | riemannianEDistOf (φ.metric s) p y < ENNReal.ofReal σ} := by
    intro b hb
    refine subset_closure ?_
    have h₁ : riemannianEDistOf (φ.metric s) q b < ENNReal.ofReal (σ / 10) :=
      hcont q hq (sn i) hiab hb
    change riemannianEDistOf (φ.metric s) p b < ENNReal.ofReal σ
    calc riemannianEDistOf (φ.metric s) p b
        ≤ riemannianEDistOf (φ.metric s) p q + riemannianEDistOf (φ.metric s) q b :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (σ / 4) + ENNReal.ofReal (σ / 10) := ENNReal.add_lt_add hqU h₁
      _ = ENNReal.ofReal (σ / 4 + σ / 10) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal σ := ENNReal.ofReal_le_ofReal (by linarith)
  have hacc : IsLeftAccumulationTime I (sn i) := φ.isLeftAccumulationTime_of_dim_ne_zero hn hi q
  have hy' : edist (φ.slice ⟨sn i, hi⟩ q) (w i) < ENNReal.ofReal (c * σ) := by
    rw [hqz]
    exact hzw
  obtain ⟨q', hq'w, hd⟩ :=
    φ.exists_slice_eq_riemannianEDistOf_eq_of_isIntrinsicAt hi hacc (hsint i) hcpt hsub hy'
  have h₁ : riemannianEDistOf (φ.metric s) q q' < ENNReal.ofReal (σ / 10) :=
    hcont q hq (sn i) hiab (show riemannianEDistOf (φ.metric (sn i)) q q' <
      ENNReal.ofReal (c * σ) from hd ▸ hy')
  have hq'K : q' ∈ K' := by
    change riemannianEDistOf (φ.metric s) p q' ≤ ENNReal.ofReal (σ / 2)
    calc riemannianEDistOf (φ.metric s) p q'
        ≤ riemannianEDistOf (φ.metric s) p q + riemannianEDistOf (φ.metric s) q q' :=
          riemannianEDistOf_triangle _ _ _ _
      _ ≤ ENNReal.ofReal (σ / 4) + ENNReal.ofReal (σ / 10) := add_le_add hqU.le h₁.le
      _ = ENNReal.ofReal (σ / 4 + σ / 10) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (σ / 2) := ENNReal.ofReal_le_ofReal (by linarith)
  exact hne' hiab q' hq'K hq'w

/-- **Mass concentration near the worldline** (a corollary of Lemma 9.19(a); Bamler,
Inventiones 2023, `Lem_HK_regular_weak`, assertion (a)). Requested for P-918; not used by the
accepted Proposition 9.18 route; available for Lemma 9.19(b). Unconditional, as Lemma 9.19(a)
and Claim 9.19.1 are.

For `n`, `H` and `ε > 0` there is `D = D(H, n, ε) > 0` with the following property. Let `𝒳` be
an `H`-concentrated, almost always intrinsic metric flow over a left-open interval `I`, `φ` a
regular chart of dimension `n`, `p` a point of `M'`, `t₀ < t` times of `I` in the chart
interval, `r > 0` with `t - t₀ ≤ r²`, the closure of `B_{g'_t}(p, r)` compact and `|Rm| ≤ r⁻²`
on `P(p; r, -(t - t₀))`. Then there is `τ₀ > 0` (depending on the chart data) such that, for
`x := φ_t(p)` and every chart time `s ∈ (t - τ₀, t)`,
`ν_{x;s}(φ_s(B_{g'_s}(p, D √(t - s)))) ≥ 1 - ε`.

The chart time `s` need not be intrinsic, and ball agreement (`F.RegularBallsAgree`,
Proposition 9.17(c), integration IC-31) is **not** assumed. Proof: Lemma 9.19(a) with `A = 1`
gives `d_{W₁}(δ_{x(s)}, ν_{x;s}) ≤ C √(t - s)` with `C = C(H, 1, n)`, so by Markov's inequality
`ν_{x;s}(B(x(s), c₀σ/2)) ≥ 1 - ε` for `σ := D √(t - s)` and `D := 2C/(c₀ ε)`, where `c₀` is the
constant of Claim 9.19.1 for `(n, 1)`. The metric ball lies in `φ_s(B_{g'_s}(p, σ))`: take
intrinsic times `s_i ↗ s` and `H`-centers of `x(s)` and of `y` at `s_i`, apply the chart
intrinsic step (S6) at `s_i` and pass to the limit by S5(i) and S5(ii). The compactness at `s_i`
comes from the containment of Claim 9.19.1 at final time `s` and scale `σ`, whose hypotheses
follow from the Claim at final time `t` and scale `r` once `σ < c₀ r`; hence
`τ₀ := min(t - t₀, (c₀ r / D)²)`. For `n = 0` the kernel is the Dirac mass at `φ_s(p)` (Z0) and
`D = 1`. -/
theorem RegularChart.exists_kernel_image_ball_ge_one_sub (n : ℕ) (H : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
      F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
      ∀ (φ : F.RegularChart), φ.dim = n →
      ∀ (p : φ.Carrier) (t₀ t : I), (t₀ : ℝ) ∈ φ.times → ∀ (ht : (t : ℝ) ∈ φ.times), t₀ < t →
        ∀ {r : ℝ}, 0 < r → (t : ℝ) - t₀ ≤ r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t r (-((t : ℝ) - t₀)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        ∃ τ₀ : ℝ, 0 < τ₀ ∧
          ∀ (s : I) (hs : (s : ℝ) ∈ φ.times) (hst : s < t), (t : ℝ) - τ₀ < s →
            1 - ENNReal.ofReal ε ≤ F.kernel s t hst.le (φ.slice ⟨t, ht⟩ p)
              (φ.slice ⟨s, hs⟩ ''
                riemannianBallOf (φ.metric s) p (D * Real.sqrt ((t : ℝ) - s))) := by
  by_cases hn : n = 0
  · -- `n = 0` (Z0): the kernel is the Dirac mass at `φ_s(p)`
    refine ⟨1, one_pos, ?_⟩
    intro I F hI hIl hH _ φ hdim p _ t _ ht _ r _ _ _ _
    refine ⟨1, one_pos, fun s hs hst _ => ?_⟩
    have hst' : (s : ℝ) < t := hst
    have hacc : IsLeftAccumulationTime I s := by
      obtain ⟨s', hs', hs's⟩ := hIl s s.2
      exact isLeftAccumulationTime_of_ordConnected hI s ⟨⟨s', hs'⟩, hs's⟩
    rw [φ.kernel_eq_dirac_of_dim_eq_zero_of_isHConcentrated hH (hdim.trans hn) hs ht hacc hst.le p]
    refine tsub_le_self.trans (le_of_eq (Measure.dirac_apply_of_mem ?_).symm)
    refine mem_image_of_mem _ ?_
    change riemannianEDistOf (φ.metric s) p p < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (mul_pos one_pos (Real.sqrt_pos.2 (sub_pos.2 hst')))
  obtain ⟨C, hC, hW⟩ := RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt n H 1
  obtain ⟨c₀, c₁, hc₁, hc₁₀, hc₀₁, hclaim⟩ :=
    RegularChart.exists_mul_measure_image_ball_le_initial n hn 1
  have hc₀ : 0 < c₀ := hc₁.trans_le hc₁₀
  refine ⟨2 * C / (c₀ * ε), by positivity, ?_⟩
  intro I F hI hIl hH hai φ hdim p t₀ t h₀ ht ht₀ r hr hT hcpt hcurv
  set D := 2 * C / (c₀ * ε) with hD
  have hDpos : 0 < D := by positivity
  have ht₀' : (t₀ : ℝ) < t := ht₀
  refine ⟨min ((t : ℝ) - t₀) ((c₀ * r / D) ^ 2), lt_min (sub_pos.2 ht₀') (by positivity), ?_⟩
  intro s hs hst hτ
  have hst' : (s : ℝ) < t := hst
  have ht₀s : (t₀ : ℝ) < s := by linarith [min_le_left ((t : ℝ) - t₀) ((c₀ * r / D) ^ 2)]
  have hts : (t : ℝ) - s < (c₀ * r / D) ^ 2 := by
    linarith [min_le_right ((t : ℝ) - t₀) ((c₀ * r / D) ^ 2)]
  set σ := D * Real.sqrt ((t : ℝ) - s) with hσdef
  have hσ : 0 < σ := mul_pos hDpos (Real.sqrt_pos.2 (sub_pos.2 hst'))
  have hσr : σ < c₀ * r := by
    have h1 : Real.sqrt ((t : ℝ) - s) < c₀ * r / D := (Real.sqrt_lt' (by positivity)).2 hts
    calc σ = D * Real.sqrt ((t : ℝ) - s) := rfl
      _ < D * (c₀ * r / D) := mul_lt_mul_of_pos_left h1 hDpos
      _ = c₀ * r := by field_simp
  have hσr' : σ ≤ r := by nlinarith
  -- Lemma 9.19(a) and Markov: `ν_{x;s}(B(x(s), c₀σ/2)) ≥ 1 - ε`
  have hcurvs₀ : ∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t r (-((t : ℝ) - s)),
      CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹ := by
    intro z hz
    refine hcurv z ⟨?_, hz.2⟩
    have h := hz.1
    rw [mem_uIcc] at h ⊢
    right
    rcases h with h | h <;> constructor <;> linarith [h.1, h.2]
  have hWs := hW F hI hIl hH hai φ hdim p s t hs ht hst.le hr (by linarith) hcpt hcurvs₀
  have hWs' : wassersteinOnePrimal (Measure.dirac (φ.slice ⟨s, hs⟩ p)).toProbabilityMeasure
      (F.kernelProbability s t hst.le (φ.slice ⟨t, ht⟩ p)) ≤
        ENNReal.ofReal (ε * (c₀ * σ / 2)) := by
    refine hWs.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hσdef, hD]
    field_simp
  have hball := one_sub_ofReal_le_measure_ball_of_wassersteinOnePrimal_le _ _ (by positivity) hWs'
  -- Claim 9.19.1 at final time `t` and scale `r`: `B_{g'_s}(p, σ) ⊆ B_{g'_t}(p, r)`
  have hJ₀ : Ico (t₀ : ℝ) t ⊆ I := fun τ hτ => hI.out t₀.2 t.2 (Ico_subset_Icc_self hτ)
  have hp₀ : riemannianEDistOf (φ.metric t) p p < ENNReal.ofReal (r / 2) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (half_pos hr)
  have hcont₀ := (hclaim F φ hdim p h₀ ht ht₀.le hr (by linarith) hcpt hcurv hJ₀
    (kernelFlowFrom F t (φ.slice ⟨t, ht⟩ p) hJ₀ fun τ hτ => hτ.2.le) p hp₀).1
  have hBs : {y | riemannianEDistOf (φ.metric s) p y < ENNReal.ofReal σ} ⊆
      {y | riemannianEDistOf (φ.metric t) p y < ENNReal.ofReal r} := fun y hy =>
    (hcont₀ s ⟨ht₀s.le, hst'.le⟩ (hy.trans_le (ENNReal.ofReal_le_ofReal hσr.le))).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hcpts : IsCompact (closure {y | riemannianEDistOf (φ.metric s) p y < ENNReal.ofReal σ}) :=
    hcpt.of_isClosed_subset isClosed_closure (closure_mono hBs)
  -- the initial time `a` of the window at final time `s`
  set a := max ((s : ℝ) - σ ^ 2) ((t₀ + s) / 2)
  have has : a < s := max_lt (by nlinarith) (by linarith)
  have ha₀ : (t₀ : ℝ) < a := lt_max_of_lt_right (by linarith)
  have hsa : (s : ℝ) - a ≤ 1 * σ ^ 2 := by linarith [le_max_left ((s : ℝ) - σ ^ 2) ((t₀ + s) / 2)]
  have haφ : a ∈ φ.times := φ.ordConnected_times.out h₀ ht ⟨ha₀.le, (has.trans hst').le⟩
  have hab : Icc a (s : ℝ) ⊆ φ.openTimes := by
    intro τ hτ
    have hτ' : τ ∈ Ioo (t₀ : ℝ) t := ⟨ha₀.trans_le hτ.1, hτ.2.trans_lt hst'⟩
    refine ⟨φ.ordConnected_times.out h₀ ht (Ioo_subset_Icc_self hτ'), ?_⟩
    exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds hτ'.1 hτ'.2) fun τ' hτ'' =>
      φ.ordConnected_times.out h₀ ht (Ioo_subset_Icc_self hτ''))
  have hcurvs : ∀ z ∈ StdParabolic.parabolicNbhd φ.metric p s σ (-((s : ℝ) - a)),
      CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (σ ^ 2)⁻¹ := by
    intro z hz
    have hz1 : z.1 ∈ uIcc (t : ℝ) (t + -((t : ℝ) - t₀)) := by
      have h := hz.1
      rw [mem_uIcc] at h ⊢
      right
      rcases h with h | h <;> constructor <;> linarith [h.1, h.2]
    exact (hcurv z ⟨hz1, hBs hz.2⟩).trans
      (inv_anti₀ (pow_pos hσ 2) (pow_le_pow_left₀ hσ.le hσr' 2))
  -- Claim 9.19.1 at final time `s` and scale `σ`: the containment used by the helper
  have hJs : Ico a (s : ℝ) ⊆ I := fun τ hτ =>
    φ.times_subset (φ.ordConnected_times.out haφ hs (Ico_subset_Icc_self hτ))
  have hcont : ∀ q, riemannianEDistOf (φ.metric s) p q < ENNReal.ofReal (σ / 2) →
      ∀ τ ∈ Icc a (s : ℝ),
        {y | riemannianEDistOf (φ.metric τ) q y < ENNReal.ofReal (c₀ * σ)} ⊆
          {y | riemannianEDistOf (φ.metric s) q y < ENNReal.ofReal (σ / 10)} := fun q hq =>
    (hclaim F φ hdim p haφ hs has.le hσ hsa hcpts hcurvs hJs
      (kernelFlowFrom F s (φ.slice ⟨s, hs⟩ p) hJs fun τ hτ => hτ.2.le) q hq).1
  -- the metric ball lies in the chart ball
  have hsub : Metric.ball (φ.slice ⟨s, hs⟩ p) (c₀ * σ / 2) ⊆
      φ.slice ⟨s, hs⟩ '' riemannianBallOf (φ.metric s) p σ := by
    intro y hy
    rw [Metric.mem_ball, dist_comm, ← edist_lt_ofReal] at hy
    exact mem_image_ball_of_edist_lt F hI hH hai φ (by rw [hdim]; exact hn) p hs has hab hc₀ hσ
      hcpts hcont hy
  exact hball.trans (measure_mono hsub)

end MassConcentration

end Bamler.MetricFlow

end
