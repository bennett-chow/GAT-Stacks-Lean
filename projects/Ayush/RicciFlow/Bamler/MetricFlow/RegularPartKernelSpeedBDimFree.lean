/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeed
import RicciFlow.Bamler.MetricFlow.RegularPartDimensionBoundUnconditional

/-!
# Proposition 9.16(a): the backward kernel of a regular point stays close to its worldline

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 9.16 (`Prop_HK_regular`, TeX l.5141–5151), assertion (a), with the constant
`C = C(H, A)` independent of the dimension, as printed.

## Statement (chart form)

Let `𝒳` be an `H`-concentrated, almost always intrinsic metric flow over a left-open interval
`I`, `r > 0`, `t₁ ≤ t₂` in `I`, and `x ∈ R_{t₂}` (the printed `x ∈ X_{t₂}` should read
`x ∈ R_{t₂}`, scoping memo S-89 §5 item 9). If `P := P(x; r, -(t₂ - t₁))` is unscathed,
`|Rm| ≤ r⁻²` on `P` and `t₂ - t₁ ≤ A r²`, then `d_{W₁}(δ_{x(t₁)}, ν_{x;t₁}) ≤ C(H, A) √(t₂ - t₁)`.

The chart form is that of Lemma 9.19(a)
(`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt`, module
`RegularPartKernelSpeed`): `x = φ_{t₂}(p)` for a regular chart `φ`, `x(t₁) = φ_{t₁}(p)`,
the chart ball `B_{g'_{t₂}}(p, r)` with compact closure in place of the unscathed `P`, and
`|Rm| ≤ r⁻²` on the chart parabolic neighbourhood; the chart realizes `x ∈ R_{t₂}`. The bridge
from the paper's unscathed `P` (radius `r/2`, constant `C(H, 4A)`) is the one described in that
module. The constant is fixed before the flow (`∃ C, ∀ F …`) and does not depend on `φ.dim`.

**Unconditional.** Lemma 9.19(a) has no unproved input: Claim 9.19.1 is unconditional, its
pairing being the integration lead's `RegularChart.antitoneOn_integral_mul_of_locallyLipschitz`
(IC-47), fed by the chart-Lipschitz barrier (IC-44). So Proposition 9.16(a) is unconditional on
the chart. Proposition 9.18 is used in its unconditional form (IC-38, module
`RegularPartDimensionBoundUnconditional`).

## Proof (the paper's: Proposition 9.18 and Lemma 9.19(a))

* Lemma 9.19(a) gives `C(H, A, n)` for every `n`.
* `t₁ = t₂`: both sides vanish (`√0 = 0`), so any constant serves.
* `t₁ < t₂`: the midpoint of `(t₁, t₂)` is an interior time of the chart interval (an interval
  containing `t₁` and `t₂`) and lies in `I`, so Proposition 9.18
  (`RegularChart.dim_le_floor_of_isHConcentrated`) gives `φ.dim ≤ ⌊H/4⌋`.
* `C(H, A) := ∑_{n ≤ ⌊H/4⌋} C(H, A, n)` bounds every `C(H, A, n)` with `n ≤ ⌊H/4⌋`.

Proposition 9.18 is applied at an interior time of the chart interval, not at `t₂`: the chart need
not make `t₂` an interior time.

## Main result

* `RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated`:
  Proposition 9.16(a), chart form.
-/

open Set Filter MeasureTheory Topology
open MeasureTheory.ProbabilityMeasure
open DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

/-- **Proposition 9.16(a)** (Bamler, Inventiones 2023, `Prop_HK_regular`, assertion (a), TeX
l.5141–5147), chart form, with the dimension-free constant `C = C(H, A)`.
Prop 9.16(a); unconditional (as Claim 9.19.1,
`RegularChart.exists_mul_measure_image_ball_le_initial`, and Lemma 9.19(a) are).

For `H` and `A` there is `C = C(H, A) > 0` with the following property. Let `𝒳` be an
`H`-concentrated, almost always intrinsic metric flow over a left-open interval `I`, and `φ` a
regular chart, of any dimension. Let `t₁ ≤ t₂` be times of `I` in the chart interval, `r > 0`
with `t₂ - t₁ ≤ A r²`, the closure of `B_{g_{t₂}}(p, r)` compact and `|Rm| ≤ r⁻²` on
`P(p; r, -(t₂ - t₁))`. Then, for
`x := φ_{t₂}(p)` and `x(t₁) := φ_{t₁}(p)`,
`d_{W₁}^{𝒳_{t₁}}(δ_{x(t₁)}, ν_{x;t₁}) ≤ C √(t₂ - t₁)`.

Proof: Lemma 9.19(a) (`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt`) with
`C(H, A, n)`, and Proposition 9.18 (`RegularChart.dim_le_floor_of_isHConcentrated`) at an interior
time of `[t₁, t₂]`, which gives `φ.dim ≤ ⌊H/4⌋`; take `C(H, A) := ∑_{n ≤ ⌊H/4⌋} C(H, A, n)`. -/
theorem RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated
    (H : ℝ≥0) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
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
          ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) := by
  -- Lemma 9.19(a) in every dimension `n`
  choose C hC hW using fun n : ℕ =>
    RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt.{u} n H A
  set N := ⌊(H : ℝ) / 4⌋₊ with hN
  refine ⟨∑ n ∈ Finset.range (N + 1), C n,
    Finset.sum_pos (fun n _ => hC n) Finset.nonempty_range_add_one, ?_⟩
  intro I F hI hIl hH hai φ p t₁ t₂ h₁ h₂ h₁₂ r hr hT hcpt hcurv
  refine (hW φ.dim F hI hIl hH hai φ rfl p t₁ t₂ h₁ h₂ h₁₂ hr hT hcpt hcurv).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rcases eq_or_lt_of_le h₁₂ with h | hlt
  · -- `t₁ = t₂`: both sides vanish
    subst h
    simp
  -- `t₁ < t₂`: Proposition 9.18 at the midpoint, an interior time of the chart interval
  have hlt' : (t₁ : ℝ) < t₂ := hlt
  have hsub : Ioo (t₁ : ℝ) t₂ ⊆ φ.times :=
    Ioo_subset_Icc_self.trans (φ.ordConnected_times.out h₁ h₂)
  have hm : ((t₁ : ℝ) + t₂) / 2 ∈ Ioo (t₁ : ℝ) t₂ := ⟨by linarith, by linarith⟩
  have hdim : φ.dim ≤ N :=
    φ.dim_le_floor_of_isHConcentrated hI hIl hH hai p ⟨_, φ.times_subset (hsub hm)⟩ (hsub hm)
      (mem_of_superset (Ioo_mem_nhds hm.1 hm.2) hsub)
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun n _ => (hC n).le) (Finset.mem_range.2 (Nat.lt_add_one_of_le hdim)))
    (Real.sqrt_nonneg _)

/-- **Consumer: one constant for every chart dimension.** The constant of Proposition 9.16(a)
serves Lemma 9.19(a) (`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt`) in all
dimensions `n` at once; Lemma 9.19(a) alone gives a constant for each `n`. -/
example (H : ℝ≥0) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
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
  obtain ⟨C, hC, hW⟩ :=
    RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated.{u} H A
  exact ⟨C, hC, fun _ _ F hI hIl hH hai φ _ => hW F hI hIl hH hai φ⟩

end Bamler.MetricFlow

end
