/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeedB
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeedBBridge
import RicciFlow.Bamler.MetricFlow.RegularPartDimensionBoundUnconditional
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional

/-!
# Lemma 9.19(b): both alternatives, and the form without an extra hypothesis

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.19
(`Lem_HK_regular_weak`, TeX l.5193–5332), assertion (b), whose extra hypothesis is "`𝒳` is
intrinsic at time `t₁` or Proposition 9.17(c) holds". Blueprint bp919, checkpoint CP4, node H1
(with S7 from `RegularPartKernelSpeedBBridge`).

## Main results (chart form; constants fixed before the flow)

* `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_regularBallsAgreeAt`: alternative (ii),
  Proposition 9.17(c) at the time `t₁` (`RegularBallsAgreeAt F t₁`), `c = c(H, n)`,
  `C = C(H, n)`.
* `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isIntrinsicAt_or_regularBallsAgree`: the
  printed disjunction, "`𝒳` intrinsic at `t₁` or Proposition 9.17(c)".
* `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter`: **no extra hypothesis**:
  Proposition 9.17(c) holds for every `H`-concentrated, almost always intrinsic metric flow over a
  left-open interval (integration IC-31, `regularBallsAgree_of_isHConcentrated`), so the second
  alternative is automatic.
* `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated` and
  `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isIntrinsicAt_of_isHConcentrated`: the same
  with `c = c(H)` and `C = C(H)` independent of the dimension, as printed in Proposition 9.16(b),
  by Proposition 9.18 (`RegularChart.dim_le_floor_of_isHConcentrated`, IC-38: `dim ≤ ⌊H/4⌋`).
  Proposition 9.16(b) with its printed conclusion (`y ∈ P`, `d_{t₂}(x, y) ≤ C(H) √(t₂ - t₁)`) is
  the corollary
  `RegularChart.exists_mem_image_ball_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated`
  (`RegularPartKernelSpeedBProp916`).

## The admissibility hypothesis `t₁ ∈ openTimes φ`

The Proposition 9.17(c) alternative is a statement about the regular part at time `t₁`; it
applies to the chart ball around `x(t₁) = φ_{t₁}(p)` once `x(t₁)` is a regular point seen by `φ`,
that is, once `φ` is admissible at `t₁` (`t₁ ∈ openTimes φ`: the chart interval is a
neighbourhood of `t₁` in `I`). In the paper this is part of the hypothesis "`P` is unscathed"
(`P ⊂ R` contains the slice at `t₁`, and a regular chart over `P` can be taken slightly enlarged
in time, blueprint §1.5). The intrinsic alternative (i)
(`RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isIntrinsicAt`) does not need it.

**Unconditional.** No unproved input: Claim 9.19.1 is unconditional, its pairing being the
integration lead's `RegularChart.antitoneOn_integral_mul_of_locallyLipschitz` (IC-47), fed by the
chart-Lipschitz barrier (IC-44). The admissibility hypothesis `t₁ ∈ openTimes φ` (above) is
unaffected.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

/-- **Lemma 9.19(b), alternative (ii): Proposition 9.17(c) at `t₁`** (Bamler, Inventiones 2023,
`Lem_HK_regular_weak`, assertion (b); corrections C2 and F2), in chart form.
Lemma 9.19(b); unconditional (as Claim 9.19.1 and Lemma 9.19(a) are).

The constants are those of `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_chartBallsAgreeAt`:
`c = c(H, n) > 0`, `C = C(H, n) > 0`. If the assertion of Proposition 9.17(c) holds at `t₁` and
`φ` is admissible at `t₁`, chart balls agree at `t₁` (node S7,
`RegularChart.chartBallsAgreeAt_of_regularBallsAgreeAt`). -/
theorem RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_regularBallsAgreeAt (n : ℕ)
    (H : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
      F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
      ∀ (φ : F.RegularChart), φ.dim = n →
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ ≤ t₂), (t₁ : ℝ) ∈ φ.openTimes → ∀ {r : ℝ}, 0 < r →
        (t₂ : ℝ) - t₁ ≤ c * r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        F.RegularBallsAgreeAt t₁ →
        ∀ y : F.Slice t₂, F.IsHCenter H t₁ t₂ h₁₂ y (φ.slice ⟨t₁, h₁⟩ p) →
          ∃ q, φ.slice ⟨t₂, h₂⟩ q = y ∧
            riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal (99 / 100 * r) ∧
            riemannianEDistOf (φ.metric t₂) p q ≤
              ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) ∧
            edist (φ.slice ⟨t₂, h₂⟩ p) y ≤ ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) := by
  obtain ⟨c, C, hc, hC, hcore⟩ :=
    RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_chartBallsAgreeAt.{u} n H
  refine ⟨c, C, hc, hC, ?_⟩
  intro I F hI hIl hH hai φ hdim p t₁ t₂ h₁ h₂ h₁₂ hopen r hr hT hcpt hcurv hagree
  have hacc : IsLeftAccumulationTime I t₁ := by
    obtain ⟨s, hs, hst⟩ := hIl t₁ t₁.2
    exact isLeftAccumulationTime_of_ordConnected hI t₁ ⟨⟨s, hs⟩, hst⟩
  exact hcore F hI hIl hH hai φ hdim p t₁ t₂ h₁ h₂ h₁₂ hr hT hcpt hcurv
    (φ.chartBallsAgreeAt_of_regularBallsAgreeAt hopen hacc hagree p (r / 2))

/-- **Lemma 9.19(b) with the printed alternative "`𝒳` intrinsic at `t₁` or Proposition 9.17(c)
holds"** (Bamler, Inventiones 2023, `Lem_HK_regular_weak`, assertion (b); corrections C2 and F2),
in chart form. Lemma 9.19(b); unconditional (as Claim 9.19.1 and Lemma 9.19(a) are).
Constants `c = c(H, n) > 0`, `C = C(H, n) > 0`; the chart is admissible at `t₁`. -/
theorem RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isIntrinsicAt_or_regularBallsAgree
    (n : ℕ) (H : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
      F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
      ∀ (φ : F.RegularChart), φ.dim = n →
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ ≤ t₂), (t₁ : ℝ) ∈ φ.openTimes → ∀ {r : ℝ}, 0 < r →
        (t₂ : ℝ) - t₁ ≤ c * r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        F.IsIntrinsicAt t₁ ∨ F.RegularBallsAgree →
        ∀ y : F.Slice t₂, F.IsHCenter H t₁ t₂ h₁₂ y (φ.slice ⟨t₁, h₁⟩ p) →
          ∃ q, φ.slice ⟨t₂, h₂⟩ q = y ∧
            riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal (99 / 100 * r) ∧
            riemannianEDistOf (φ.metric t₂) p q ≤
              ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) ∧
            edist (φ.slice ⟨t₂, h₂⟩ p) y ≤ ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) := by
  obtain ⟨c, C, hc, hC, hcore⟩ :=
    RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_chartBallsAgreeAt.{u} n H
  refine ⟨c, C, hc, hC, ?_⟩
  intro I F hI hIl hH hai φ hdim p t₁ t₂ h₁ h₂ h₁₂ hopen r hr hT hcpt hcurv halt
  have hacc : IsLeftAccumulationTime I t₁ := by
    obtain ⟨s, hs, hst⟩ := hIl t₁ t₁.2
    exact isLeftAccumulationTime_of_ordConnected hI t₁ ⟨⟨s, hs⟩, hst⟩
  refine hcore F hI hIl hH hai φ hdim p t₁ t₂ h₁ h₂ h₁₂ hr hT hcpt hcurv ?_
  rcases halt with hint | hagree
  · exact φ.chartBallsAgreeAt_of_isIntrinsicAt hacc hint p (r / 2)
  · exact φ.chartBallsAgreeAt_of_regularBallsAgreeAt hopen hacc (hagree t₁) p (r / 2)

/-- **Lemma 9.19(b) without an extra hypothesis** (Bamler, Inventiones 2023, `Lem_HK_regular_weak`,
assertion (b); corrections C2 and F2), in chart form: for `H`-concentrated, almost always
intrinsic metric flows over a left-open interval, Proposition 9.17(c) holds unconditionally
(integration IC-31, `regularBallsAgree_of_isHConcentrated`), so the alternative of the lemma is
automatic. Lemma 9.19(b); unconditional (as Claim 9.19.1 and Lemma 9.19(a) are).

For `n` and `H` there are `c = c(H, n) > 0` and `C = C(H, n) > 0` with the following property.
Let `𝒳` be an `H`-concentrated, almost always intrinsic metric flow over a left-open interval `I`
and `φ` a regular chart of dimension `n`. Let `t₁ ≤ t₂` be times of `I` in the chart interval
with `φ` admissible at `t₁`, `r > 0` with `t₂ - t₁ ≤ c r²`, the closure of `B_{g'_{t₂}}(p, r)`
compact and `|Rm| ≤ r⁻²` on `P(p; r, -(t₂ - t₁))`. If `x(t₁) = φ_{t₁}(p)` is an `H`-center of
`y ∈ X_{t₂}`, then `y = φ_{t₂}(q)` with `d_{g'_{t₂}}(p, q) < 0.99 r` and
`d_{t₂}(φ_{t₂}(p), y) ≤ d_{g'_{t₂}}(p, q) ≤ C √(t₂ - t₁)`. -/
theorem RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter (n : ℕ) (H : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
      F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
      ∀ (φ : F.RegularChart), φ.dim = n →
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ ≤ t₂), (t₁ : ℝ) ∈ φ.openTimes → ∀ {r : ℝ}, 0 < r →
        (t₂ : ℝ) - t₁ ≤ c * r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        ∀ y : F.Slice t₂, F.IsHCenter H t₁ t₂ h₁₂ y (φ.slice ⟨t₁, h₁⟩ p) →
          ∃ q, φ.slice ⟨t₂, h₂⟩ q = y ∧
            riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal (99 / 100 * r) ∧
            riemannianEDistOf (φ.metric t₂) p q ≤
              ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) ∧
            edist (φ.slice ⟨t₂, h₂⟩ p) y ≤ ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) := by
  obtain ⟨c, C, hc, hC, hii⟩ :=
    RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_regularBallsAgreeAt.{u} n H
  refine ⟨c, C, hc, hC, ?_⟩
  intro I F hI hIl hH hai φ hdim p t₁ t₂ h₁ h₂ h₁₂ hopen r hr hT hcpt hcurv
  exact hii F hI hIl hH hai φ hdim p t₁ t₂ h₁ h₂ h₁₂ hopen hr hT hcpt hcurv
    ((regularBallsAgree_iff_forall_regularBallsAgreeAt.1
      (regularBallsAgree_of_isHConcentrated hH hai hI hIl)) t₁)

/-- **Lemma 9.19(b) without an extra hypothesis, dimension-free constants** (Bamler, Inventiones
2023, `Lem_HK_regular_weak`, assertion (b), with `c = c(H)` and `C = C(H)` as printed in
Proposition 9.16(b)), in chart form. Lemma 9.19(b); unconditional (as Claim 9.19.1 and
Lemma 9.19(a) are).

The hypotheses are those of `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter`, for a
regular chart of any dimension. Proposition 9.18 (`RegularChart.dim_le_floor_of_isHConcentrated`,
at an interior time of `[t₁, t₂]`) gives `φ.dim ≤ ⌊H/4⌋` when `t₁ < t₂`; take
`c(H) = min_{n ≤ ⌊H/4⌋} c(H, n)` and `C(H) = ∑_{n ≤ ⌊H/4⌋} C(H, n)`. For `t₁ = t₂` both bounds
vanish. -/
theorem RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated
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
          ∃ q, φ.slice ⟨t₂, h₂⟩ q = y ∧
            riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal (99 / 100 * r) ∧
            riemannianEDistOf (φ.metric t₂) p q ≤
              ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) ∧
            edist (φ.slice ⟨t₂, h₂⟩ p) y ≤ ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) := by
  choose c C hc hC hmain using fun n : ℕ =>
    RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter.{u} n H
  set N := ⌊(H : ℝ) / 4⌋₊ with hN
  refine ⟨(Finset.range (N + 1)).inf' Finset.nonempty_range_add_one c,
    ∑ n ∈ Finset.range (N + 1), C n, (Finset.lt_inf'_iff _).2 fun n _ => hc n,
    Finset.sum_pos (fun n _ => hC n) Finset.nonempty_range_add_one, ?_⟩
  intro I F hI hIl hH hai φ p t₁ t₂ h₁ h₂ h₁₂ hopen r hr hT hcpt hcurv y hy
  rcases eq_or_lt_of_le h₁₂ with h | hlt
  · -- `t₁ = t₂`: both bounds vanish
    subst h
    obtain ⟨q, hq, h1, h2, h3⟩ := hmain φ.dim F hI hIl hH hai φ rfl p t₁ t₁ h₁ h₂ h₁₂ hopen
      hr (by rw [sub_self]; exact (mul_pos (hc _) (by positivity)).le) hcpt hcurv y hy
    refine ⟨q, hq, h1, ?_, ?_⟩
    · simpa only [sub_self, Real.sqrt_zero, mul_zero] using h2
    · simpa only [sub_self, Real.sqrt_zero, mul_zero] using h3
  -- `t₁ < t₂`: Proposition 9.18 at the midpoint gives `φ.dim ≤ ⌊H/4⌋`
  have hlt' : (t₁ : ℝ) < t₂ := hlt
  have hsub : Ioo (t₁ : ℝ) t₂ ⊆ φ.times :=
    Ioo_subset_Icc_self.trans (φ.ordConnected_times.out h₁ h₂)
  have hm : ((t₁ : ℝ) + t₂) / 2 ∈ Ioo (t₁ : ℝ) t₂ := ⟨by linarith, by linarith⟩
  have hdim : φ.dim ≤ N :=
    φ.dim_le_floor_of_isHConcentrated hI hIl hH hai p ⟨_, φ.times_subset (hsub hm)⟩ (hsub hm)
      (mem_of_superset (Ioo_mem_nhds hm.1 hm.2) hsub)
  have hmem : φ.dim ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_add_one_of_le hdim)
  have hcle : (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one c ≤ c φ.dim :=
    Finset.inf'_le _ hmem
  have hCle : C φ.dim ≤ ∑ n ∈ Finset.range (N + 1), C n :=
    Finset.single_le_sum (fun n _ => (hC n).le) hmem
  obtain ⟨q, hq, h1, h2, h3⟩ := hmain φ.dim F hI hIl hH hai φ rfl p t₁ t₂ h₁ h₂ h₁₂ hopen hr
    (hT.trans (mul_le_mul_of_nonneg_right hcle (sq_nonneg r))) hcpt hcurv y hy
  have hmono : ENNReal.ofReal (C φ.dim * Real.sqrt ((t₂ : ℝ) - t₁)) ≤
      ENNReal.ofReal ((∑ n ∈ Finset.range (N + 1), C n) * Real.sqrt ((t₂ : ℝ) - t₁)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCle (Real.sqrt_nonneg _))
  exact ⟨q, hq, h1, h2.trans hmono, h3.trans hmono⟩

/-- **Lemma 9.19(b), alternative (i), dimension-free constants** (Bamler, Inventiones 2023,
`Lem_HK_regular_weak`, assertion (b), with `c = c(H)` and `C = C(H)`), in chart form: `𝒳`
intrinsic at `t₁`; no admissibility of the chart at `t₁` is needed. Lemma 9.19(b);
unconditional (as Claim 9.19.1 and Lemma 9.19(a) are). Proof as for
`RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated`, from
`RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isIntrinsicAt`. -/
theorem RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isIntrinsicAt_of_isHConcentrated
    (H : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
      F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
      ∀ (φ : F.RegularChart),
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ ≤ t₂) {r : ℝ}, 0 < r → (t₂ : ℝ) - t₁ ≤ c * r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        F.IsIntrinsicAt t₁ →
        ∀ y : F.Slice t₂, F.IsHCenter H t₁ t₂ h₁₂ y (φ.slice ⟨t₁, h₁⟩ p) →
          ∃ q, φ.slice ⟨t₂, h₂⟩ q = y ∧
            riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal (99 / 100 * r) ∧
            riemannianEDistOf (φ.metric t₂) p q ≤
              ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) ∧
            edist (φ.slice ⟨t₂, h₂⟩ p) y ≤ ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) := by
  choose c C hc hC hmain using fun n : ℕ =>
    RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isIntrinsicAt.{u} n H
  set N := ⌊(H : ℝ) / 4⌋₊ with hN
  refine ⟨(Finset.range (N + 1)).inf' Finset.nonempty_range_add_one c,
    ∑ n ∈ Finset.range (N + 1), C n, (Finset.lt_inf'_iff _).2 fun n _ => hc n,
    Finset.sum_pos (fun n _ => hC n) Finset.nonempty_range_add_one, ?_⟩
  intro I F hI hIl hH hai φ p t₁ t₂ h₁ h₂ h₁₂ r hr hT hcpt hcurv hint y hy
  rcases eq_or_lt_of_le h₁₂ with h | hlt
  · subst h
    obtain ⟨q, hq, h1, h2, h3⟩ := hmain φ.dim F hI hIl hH hai φ rfl p t₁ t₁ h₁ h₂ h₁₂
      hr (by rw [sub_self]; exact (mul_pos (hc _) (by positivity)).le) hcpt hcurv hint y hy
    refine ⟨q, hq, h1, ?_, ?_⟩
    · simpa only [sub_self, Real.sqrt_zero, mul_zero] using h2
    · simpa only [sub_self, Real.sqrt_zero, mul_zero] using h3
  have hlt' : (t₁ : ℝ) < t₂ := hlt
  have hsub : Ioo (t₁ : ℝ) t₂ ⊆ φ.times :=
    Ioo_subset_Icc_self.trans (φ.ordConnected_times.out h₁ h₂)
  have hm : ((t₁ : ℝ) + t₂) / 2 ∈ Ioo (t₁ : ℝ) t₂ := ⟨by linarith, by linarith⟩
  have hdim : φ.dim ≤ N :=
    φ.dim_le_floor_of_isHConcentrated hI hIl hH hai p ⟨_, φ.times_subset (hsub hm)⟩ (hsub hm)
      (mem_of_superset (Ioo_mem_nhds hm.1 hm.2) hsub)
  have hmem : φ.dim ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_add_one_of_le hdim)
  have hcle : (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one c ≤ c φ.dim :=
    Finset.inf'_le _ hmem
  have hCle : C φ.dim ≤ ∑ n ∈ Finset.range (N + 1), C n :=
    Finset.single_le_sum (fun n _ => (hC n).le) hmem
  obtain ⟨q, hq, h1, h2, h3⟩ := hmain φ.dim F hI hIl hH hai φ rfl p t₁ t₂ h₁ h₂ h₁₂ hr
    (hT.trans (mul_le_mul_of_nonneg_right hcle (sq_nonneg r))) hcpt hcurv hint y hy
  have hmono : ENNReal.ofReal (C φ.dim * Real.sqrt ((t₂ : ℝ) - t₁)) ≤
      ENNReal.ofReal ((∑ n ∈ Finset.range (N + 1), C n) * Real.sqrt ((t₂ : ℝ) - t₁)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCle (Real.sqrt_nonneg _))
  exact ⟨q, hq, h1, h2.trans hmono, h3.trans hmono⟩

end Bamler.MetricFlow

end
