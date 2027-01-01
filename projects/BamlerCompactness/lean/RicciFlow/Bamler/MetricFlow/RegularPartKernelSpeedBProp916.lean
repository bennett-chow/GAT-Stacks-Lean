/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeedBDimFree
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeedBHeadline

/-!
# Proposition 9.16: conjugate heat kernels near regular points move slowly

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 9.16 (`Prop_HK_regular`, TeX l.5141–5152), assertions (a) and (b), with the
dimension-free constants `C(H, A)`, `c(H)` and `C(H)` as printed.

## Statement as printed

Let `𝒳` be an `H`-concentrated, almost always intrinsic metric flow over a left-open interval
`I` with regular part `R`, `r > 0`, `t₁ ≤ t₂` in `I`, `x ∈ X_{t₂}`, and assume that
`P := P(x; r, -(t₂ - t₁))` is unscathed and `|Rm| ≤ r⁻²` on `P`. Then:
* (a) if `t₂ - t₁ ≤ A r²`, then `d_{W₁}^{X_{t₁}}(δ_{x(t₁)}, ν_{x;t₁}) ≤ C(H, A) √(t₂ - t₁)`;
* (b) if `t₂ - t₁ ≤ c(H) r²` and `x(t₁)` is an `H`-center of some `y ∈ X_{t₂}`, then
  `y ∈ P ⊂ R` and `d_{t₂}(x, y) ≤ C(H) √(t₂ - t₁)`.

## Chart form, and how it differs from the printed statement

The chart form of blueprint bp919 (§1.5) is used, as for Lemma 9.19:
* `x = φ_{t₂}(p)` for a regular chart `φ` of any dimension, and `x(t₁) = φ_{t₁}(p)`; so
  `x ∈ R_{t₂}` (the printed `x ∈ X_{t₂}` should read `x ∈ R_{t₂}`, scoping memo S-89 §5 item 9);
* "`P` unscathed" is read as: `t₁`, `t₂` are chart times and the closure of the chart ball
  `B_{g'_{t₂}}(p, r)` is compact; `|Rm| ≤ r⁻²` is asked on the chart parabolic neighbourhood
  `P(p; r, -(t₂ - t₁))`. The bridge from the paper's unscathed `P` (apply the theorem at radius
  `r/2`) is described in `RegularPartKernelSpeed`; the construction of a chart over `P` is not
  formalized;
* for (b), additionally `t₁ ∈ openTimes φ`: the chart is admissible at the bottom time, so that
  `x(t₁)` is a regular point seen by `φ`. This is the chart reading of "`P` unscathed", whose
  bottom slice lies in `R` (a regular chart over `P` can be taken slightly enlarged in time,
  blueprint §1.5); see `RegularPartKernelSpeedBHeadline`;
* "`y ∈ P`" is read as `y ∈ φ_{t₂}(B_{g'_{t₂}}(p, r))`, the time-`t₂` slice of the chart `P`,
  a set of regular points; `d_{t₂}(x, y)` is the slice distance `edist`;
* `I.OrdConnected` is a structural hypothesis (an interval);
* the constants are fixed before the flow (`∃ c C, ∀ F …`) and do not depend on `φ.dim`.

CP4's headline `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated`
is Proposition 9.16(b) in this chart form with a sharper conclusion (`d_{g'_{t₂}}(p, q) < 99r/100`
and `d_{g'_{t₂}}(p, q) ≤ C √(t₂ - t₁)` for the chart preimage `q` of `y`); this module restates it
with the printed conclusion.

**Unconditional.** No unproved input: Claim 9.19.1, and hence Lemma 9.19, is unconditional, its
pairing being the integration lead's `RegularChart.antitoneOn_integral_mul_of_locallyLipschitz`
(IC-47), fed by the chart-Lipschitz barrier (IC-44). The chart-form readings listed above
(including `t₁ ∈ openTimes φ` for (b)) are unaffected.

## Main results

* `RegularChart.exists_mem_image_ball_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated`:
  Proposition 9.16(b).
* `RegularChart.exists_kernel_speed_bounds_of_isHConcentrated`: Proposition 9.16, assertions (a)
  and (b) on the same data, with `c(H)` and `C(H)` chosen before `A`. Assertion (a) alone is
  `RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated`
  (`RegularPartKernelSpeedBDimFree`).
-/

open Set Filter MeasureTheory Topology
open MeasureTheory.ProbabilityMeasure
open DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

/-- **Proposition 9.16(b)** (Bamler, Inventiones 2023, `Prop_HK_regular`, assertion (b), TeX
l.5148–5150), chart form, with the dimension-free constants `c = c(H)` and `C = C(H)`.
Prop 9.16(b); unconditional (as Claim 9.19.1 and Lemma 9.19 are).

For `H` there are `c = c(H) > 0` and `C = C(H) > 0` with the following property. Let `𝒳` be an
`H`-concentrated, almost always intrinsic metric flow over a left-open interval `I`, and `φ` a
regular chart, of any dimension. Let `t₁ ≤ t₂` be times of `I` in the chart interval with
`t₁ ∈ openTimes φ`, `r > 0` with `t₂ - t₁ ≤ c r²`, the closure of `B_{g'_{t₂}}(p, r)` compact and
`|Rm| ≤ r⁻²` on `P(p; r, -(t₂ - t₁))`. If `x(t₁) := φ_{t₁}(p)` is an `H`-center of
`y ∈ X_{t₂}`, then `y ∈ φ_{t₂}(B_{g'_{t₂}}(p, r))` (the printed `y ∈ P ⊂ R`) and
`d_{t₂}(x, y) ≤ C √(t₂ - t₁)` for `x := φ_{t₂}(p)`.

The hypothesis `t₁ ∈ openTimes φ` is the chart reading of "`P` unscathed" at the bottom time
(see the module docstring); the printed statement has no separate hypothesis. Proof: CP4's
headline `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated`, which
gives the chart preimage `q` of `y` with `d_{g'_{t₂}}(p, q) < 99r/100`. -/
theorem RegularChart.exists_mem_image_ball_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated
    (H : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
      F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
      ∀ (φ : F.RegularChart),
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ ≤ t₂), (t₁ : ℝ) ∈ φ.openTimes → ∀ {r : ℝ}, 0 < r →
        (t₂ : ℝ) - t₁ ≤ c * r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        ∀ y : F.Slice t₂, F.IsHCenter H t₁ t₂ h₁₂ y (φ.slice ⟨t₁, h₁⟩ p) →
          y ∈ φ.slice ⟨t₂, h₂⟩ '' {q | riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal r} ∧
            edist (φ.slice ⟨t₂, h₂⟩ p) y ≤ ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) := by
  obtain ⟨c, C, hc, hC, hb⟩ :=
    RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated.{u} H
  refine ⟨c, C, hc, hC, ?_⟩
  intro I F hI hIl hH hai φ p t₁ t₂ h₁ h₂ h₁₂ hopen r hr hT hcpt hcurv y hy
  obtain ⟨q, hq, hqr, -, hxy⟩ :=
    hb F hI hIl hH hai φ p t₁ t₂ h₁ h₂ h₁₂ hopen hr hT hcpt hcurv y hy
  exact ⟨⟨q, hqr.trans_le (ENNReal.ofReal_le_ofReal (by linarith)), hq⟩, hxy⟩

/-- **Proposition 9.16** (Bamler, Inventiones 2023, `Prop_HK_regular`, assertions (a) and (b),
TeX l.5141–5152), chart form, with the dimension-free constants `C_a = C(H, A)`, `c = c(H)` and
`C = C(H)`. Prop 9.16; unconditional (as Claim 9.19.1 and Lemma 9.19 are).

For `H` there are `c, C > 0` and then, for each `A`, a `C_a > 0`, all fixed before the flow
(`c` and `C` do not depend on `A`), with the following property.
Let `𝒳` be an `H`-concentrated, almost always intrinsic metric flow over a left-open interval
`I`, and `φ` a regular chart, of any dimension. Let `t₁ ≤ t₂` be times of `I` in the chart
interval and `r > 0`, with the closure of `B_{g'_{t₂}}(p, r)` compact and `|Rm| ≤ r⁻²` on
`P(p; r, -(t₂ - t₁))`; write `x := φ_{t₂}(p)` and `x(t₁) := φ_{t₁}(p)`. Then:
* (a) if `t₂ - t₁ ≤ A r²`, then `d_{W₁}^{X_{t₁}}(δ_{x(t₁)}, ν_{x;t₁}) ≤ C_a √(t₂ - t₁)`;
* (b) if `t₁ ∈ openTimes φ` and `t₂ - t₁ ≤ c r²`, and `x(t₁)` is an `H`-center of
  `y ∈ X_{t₂}`, then `y ∈ φ_{t₂}(B_{g'_{t₂}}(p, r))` and `d_{t₂}(x, y) ≤ C √(t₂ - t₁)`.

Assertion (a) is
`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated` and
assertion (b) is
`RegularChart.exists_mem_image_ball_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated`; the
hypothesis `t₁ ∈ openTimes φ` of (b) is the chart reading of "`P` unscathed" (module
docstring). -/
theorem RegularChart.exists_kernel_speed_bounds_of_isHConcentrated (H : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ A : ℝ, ∃ Ca : ℝ, 0 < Ca ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
      F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
      ∀ (φ : F.RegularChart),
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ ≤ t₂) {r : ℝ}, 0 < r →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        ((t₂ : ℝ) - t₁ ≤ A * r ^ 2 →
          wassersteinOnePrimal (Measure.dirac (φ.slice ⟨t₁, h₁⟩ p)).toProbabilityMeasure
              (F.kernelProbability t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p)) ≤
            ENNReal.ofReal (Ca * Real.sqrt ((t₂ : ℝ) - t₁))) ∧
        ((t₁ : ℝ) ∈ φ.openTimes → (t₂ : ℝ) - t₁ ≤ c * r ^ 2 →
          ∀ y : F.Slice t₂, F.IsHCenter H t₁ t₂ h₁₂ y (φ.slice ⟨t₁, h₁⟩ p) →
            y ∈ φ.slice ⟨t₂, h₂⟩ '' {q | riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal r} ∧
              edist (φ.slice ⟨t₂, h₂⟩ p) y ≤ ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁))) := by
  obtain ⟨c, C, hc, hC, hb⟩ :=
    RegularChart.exists_mem_image_ball_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated.{u} H
  refine ⟨c, C, hc, hC, fun A => ?_⟩
  obtain ⟨Ca, hCa, ha⟩ :=
    RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated.{u} H A
  refine ⟨Ca, hCa, ?_⟩
  intro I F hI hIl hH hai φ p t₁ t₂ h₁ h₂ h₁₂ r hr hcpt hcurv
  exact ⟨fun hT => ha F hI hIl hH hai φ p t₁ t₂ h₁ h₂ h₁₂ hr hT hcpt hcurv,
    fun hopen hT => hb F hI hIl hH hai φ p t₁ t₂ h₁ h₂ h₁₂ hopen hr hT hcpt hcurv⟩

end Bamler.MetricFlow

end
