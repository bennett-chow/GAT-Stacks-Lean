/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeedBHeadline
import RicciFlow.Bamler.MetricFlow.RegularChartBarrierExamples
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicExamples

/-!
# Examples for Lemma 9.19(b)

Consumers and a non-vacuity instance of Lemma 9.19(b) (Bamler, Inventiones 2023,
`Lem_HK_regular_weak`, assertion (b), unconditional):

* one pair of constants `c(H)`, `C(H)` serves the chart form of Lemma 9.19(b) in every
  dimension `n` at once
  (`RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated` against the
  `n`-indexed forms);
* the printed conclusion "`y ∈ P` and `d_{t₂}(x, y) ≤ C √(t₂ - t₁)`": `y` lies in the chart image
  `φ_{t₂}(B_{g'_{t₂}}(p, r))` and `dist(x, y) ≤ C √(t₂ - t₁)`;
* non-vacuity on the shrinking round sphere (`sphereFlow`, `sphereChart`, dimension `2`): every
  hypothesis is discharged, both for the form without an extra hypothesis and for the intrinsic
  alternative.
-/

open Set Filter MeasureTheory
open DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

/-- **Consumer: one pair of constants for every dimension.** The dimension-free constants of
Lemma 9.19(b) serve its `n`-indexed chart form for every `n`; the `n`-indexed form alone gives
constants for each `n`. -/
example (H : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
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
  obtain ⟨c, C, hc, hC, h⟩ :=
    RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated.{u} H
  exact ⟨c, C, hc, hC, fun _ _ F hI hIl hH hai φ _ => h F hI hIl hH hai φ⟩

/-- **Consumer: the printed conclusion of Lemma 9.19(b).** Under the hypotheses of the
dimension-free form, `y` lies in the chart image of `B_{g'_{t₂}}(p, r)` (the paper's `y ∈ P`) and
`d_{t₂}(x, y) ≤ C √(t₂ - t₁)` for `x = φ_{t₂}(p)`. -/
example {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hai : F.IsAlmostAlwaysIntrinsic) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (φ : F.RegularChart),
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ ≤ t₂), (t₁ : ℝ) ∈ φ.openTimes → ∀ {r : ℝ}, 0 < r →
        (t₂ : ℝ) - t₁ ≤ c * r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        ∀ y : F.Slice t₂, F.IsHCenter H t₁ t₂ h₁₂ y (φ.slice ⟨t₁, h₁⟩ p) →
          y ∈ φ.slice ⟨t₂, h₂⟩ '' riemannianBallOf (φ.metric t₂) p r ∧
            dist (φ.slice ⟨t₂, h₂⟩ p) y ≤ C * Real.sqrt ((t₂ : ℝ) - t₁) := by
  obtain ⟨c, C, hc, hC, h⟩ :=
    RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated.{u} H
  refine ⟨c, C, hc, hC, fun φ p t₁ t₂ h₁ h₂ h₁₂ hopen r hr hT hcpt hcurv y hy => ?_⟩
  obtain ⟨q, hq, h1, -, h3⟩ :=
    h F hI hIl hH hai φ p t₁ t₂ h₁ h₂ h₁₂ hopen hr hT hcpt hcurv y hy
  refine ⟨⟨q, h1.trans_le (ENNReal.ofReal_le_ofReal (by linarith)), hq⟩, ?_⟩
  rw [edist_dist] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

section Sphere

open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere

/-- **Lemma 9.19(b) on the shrinking round sphere, no extra hypothesis**, unconditional: there is
`C` such that for every time `t₂ < 0` there is `τ > 0` with: for `t₂ - τ ≤ t₁ ≤ t₂`, every point
`p` and every `y` with `x(t₁) = φ_{t₁}(p)` an `H₂`-center of `y`, `d_{t₂}(x, y) ≤ C √(t₂ - t₁)`.
Every hypothesis is discharged: the flow is `H₂`-concentrated, intrinsic, over the left-open
interval `(-∞, 0)`, the identity chart is admissible at every time, and the curvature scale comes
from `sphereChart_exists_scale_curvDerivNorm_le` on `[t₂ - 1, t₂]`. -/
example :
    ∃ C : ℝ, 0 < C ∧ ∀ t₂ : Iio (0 : ℝ), ∃ τ : ℝ, 0 < τ ∧
      ∀ (t₁ : Iio (0 : ℝ)) (h₁₂ : t₁ ≤ t₂), (t₂ : ℝ) - τ ≤ t₁ →
        ∀ (p : sphereChart.Carrier) (y : sphereFlow.Slice t₂),
          sphereFlow.IsHCenter (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) t₁ t₂
            h₁₂ y (sphereChart.slice ⟨t₁, t₁.2⟩ p) →
          edist (sphereChart.slice ⟨t₂, t₂.2⟩ p) y ≤
            ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) := by
  obtain ⟨c, C, hc, hC, h⟩ :=
    RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated
      (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))
  refine ⟨C, hC, fun t₂ => ?_⟩
  obtain ⟨ρ, hρ, hgeom⟩ :=
    sphereChart_exists_scale_curvDerivNorm_le (t₁ := (t₂ : ℝ) - 1) (by linarith) t₂.2
  refine ⟨min 1 (c * ρ ^ 2), lt_min one_pos (by positivity), fun t₁ h₁₂ hτ p y hy => ?_⟩
  have hT : (t₂ : ℝ) - t₁ ≤ c * ρ ^ 2 := by linarith [min_le_right 1 (c * ρ ^ 2)]
  have hT1 : (t₂ : ℝ) - 1 ≤ t₁ := by linarith [min_le_left 1 (c * ρ ^ 2)]
  have h12r : (t₁ : ℝ) ≤ t₂ := h₁₂
  have hcurv : ∀ z ∈ StdParabolic.parabolicNbhd sphereChart.metric p t₂ ρ (-((t₂ : ℝ) - t₁)),
      CheegerGromovCompactness.curvDerivNorm 0 (sphereChart.metric z.1) z.2 ≤ (ρ ^ 2)⁻¹ := by
    intro z hz
    refine (hgeom p).2 z ⟨?_, hz.2⟩
    have hz1 := hz.1
    rw [mem_uIcc] at hz1 ⊢
    right
    rcases hz1 with hz1 | hz1 <;> constructor <;> linarith [hz1.1, hz1.2]
  obtain ⟨q, -, -, -, hd⟩ := h sphereFlow ordConnected_Iio forall_exists_lt_Iio
    isHConcentrated_sphereFlow isAlmostAlwaysIntrinsic_sphereFlow sphereChart p t₁ t₂ t₁.2
    t₂.2 h₁₂ ⟨t₁.2, self_mem_nhdsWithin⟩ hρ hT (hgeom p).1 hcurv y hy
  exact hd

/-- **Lemma 9.19(b) on the shrinking round sphere, intrinsic alternative**: the same with the
alternative "`𝒳` intrinsic at `t₁`" (the sphere flow is intrinsic at every time), from
`RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isIntrinsicAt_of_isHConcentrated`; the chart
`y = φ_{t₂}(q)` has `d_{g'_{t₂}}(p, q) ≤ C √(t₂ - t₁)`. -/
example :
    ∃ C : ℝ, 0 < C ∧ ∀ t₂ : Iio (0 : ℝ), ∃ τ : ℝ, 0 < τ ∧
      ∀ (t₁ : Iio (0 : ℝ)) (h₁₂ : t₁ ≤ t₂), (t₂ : ℝ) - τ ≤ t₁ →
        ∀ (p : sphereChart.Carrier) (y : sphereFlow.Slice t₂),
          sphereFlow.IsHCenter (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) t₁ t₂
            h₁₂ y (sphereChart.slice ⟨t₁, t₁.2⟩ p) →
          ∃ q, sphereChart.slice ⟨t₂, t₂.2⟩ q = y ∧
            riemannianEDistOf (sphereChart.metric t₂) p q ≤
              ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) := by
  obtain ⟨c, C, hc, hC, h⟩ :=
    RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isIntrinsicAt_of_isHConcentrated
      (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))
  refine ⟨C, hC, fun t₂ => ?_⟩
  obtain ⟨ρ, hρ, hgeom⟩ :=
    sphereChart_exists_scale_curvDerivNorm_le (t₁ := (t₂ : ℝ) - 1) (by linarith) t₂.2
  refine ⟨min 1 (c * ρ ^ 2), lt_min one_pos (by positivity), fun t₁ h₁₂ hτ p y hy => ?_⟩
  have hT : (t₂ : ℝ) - t₁ ≤ c * ρ ^ 2 := by linarith [min_le_right 1 (c * ρ ^ 2)]
  have hT1 : (t₂ : ℝ) - 1 ≤ t₁ := by linarith [min_le_left 1 (c * ρ ^ 2)]
  have h12r : (t₁ : ℝ) ≤ t₂ := h₁₂
  have hcurv : ∀ z ∈ StdParabolic.parabolicNbhd sphereChart.metric p t₂ ρ (-((t₂ : ℝ) - t₁)),
      CheegerGromovCompactness.curvDerivNorm 0 (sphereChart.metric z.1) z.2 ≤ (ρ ^ 2)⁻¹ := by
    intro z hz
    refine (hgeom p).2 z ⟨?_, hz.2⟩
    have hz1 := hz.1
    rw [mem_uIcc] at hz1 ⊢
    right
    rcases hz1 with hz1 | hz1 <;> constructor <;> linarith [hz1.1, hz1.2]
  obtain ⟨q, hq, -, hd, -⟩ := h sphereFlow ordConnected_Iio forall_exists_lt_Iio
    isHConcentrated_sphereFlow isAlmostAlwaysIntrinsic_sphereFlow sphereChart p t₁ t₂ t₁.2
    t₂.2 h₁₂ hρ hT (hgeom p).1 hcurv ((isIntrinsic_evolving ordConnected_Iio _ _ _) t₁) y hy
  exact ⟨q, hq, hd⟩

end Sphere

end Bamler.MetricFlow

end
