/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeed
import RicciFlow.Bamler.MetricFlow.RegularChartBarrierExamples
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicExamples
import RicciFlow.Bamler.MetricFlow.RegularChartMeasureExamples

/-!
# Examples for Lemma 9.19(a)

Consumers and a non-vacuity instance of
`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt` (Bamler, Inventiones 2023,
Lemma 9.19(a), unconditional):

* a consumer: on a fixed flow and chart, the worldline point `x(t₁) = φ_{t₁}(p)` is within
  `C √(t₂ - t₁)` of every `H`-center of `x = φ_{t₂}(p)` at time `t₁`, with `C` fixed before the
  point, the times and the scale (the form in which Proposition 9.16 and Lemma 9.19(b) use (a));
* non-vacuity on the shrinking round sphere (`sphereFlow`, `sphereChart`, dimension `2`): every
  hypothesis is discharged (`isHConcentrated_sphereFlow`, `isAlmostAlwaysIntrinsic_sphereFlow`,
  `sphereChart_exists_scale_curvDerivNorm_le`);
* the `n = 0` branch on the concrete `0`-dimensional chart `onePointChart`: every hypothesis is
  discharged, the curvature bound by choosing the scale from the curvature value at the single
  point (from the review R-AIR3).
-/

open Set Filter MeasureTheory
open MeasureTheory.ProbabilityMeasure
open DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

/-- **Consumer: the worldline point is close to every `H`-center.** For an `H`-concentrated,
almost always intrinsic flow over a left-open interval and a regular chart `φ`, there is `C` such
that, under the hypotheses of Lemma 9.19(a),
`d_{t₁}(x(t₁), z) ≤ C √(t₂ - t₁)` for every `H`-center `z` of `x = φ_{t₂}(p)` at `t₁`: the `W₁`
triangle inequality through `ν_{x;t₁}`. -/
example {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hai : F.IsAlmostAlwaysIntrinsic) (φ : F.RegularChart) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ ≤ t₂) {r : ℝ}, 0 < r → (t₂ : ℝ) - t₁ ≤ A * r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        ∀ z : F.Slice t₁, F.IsHCenter H t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p) z →
          dist (φ.slice ⟨t₁, h₁⟩ p) z ≤ C * Real.sqrt ((t₂ : ℝ) - t₁) := by
  obtain ⟨C, hC, hW⟩ :=
    RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt φ.dim H A
  refine ⟨C + Real.sqrt H, by positivity, ?_⟩
  intro p t₁ t₂ h₁ h₂ h₁₂ r hr hT hcpt hcurv z hz
  have h₁W := hW F hI hIl hH hai φ rfl p t₁ t₂ h₁ h₂ h₁₂ hr hT hcpt hcurv
  have h₂W := F.wassersteinOnePrimal_le_of_isHCenter t₁ t₂ h₁₂ hz
  have htri := wassersteinOnePrimal_triangle
    (Measure.dirac (φ.slice ⟨t₁, h₁⟩ p)).toProbabilityMeasure
    (F.kernelProbability t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p)) (Measure.dirac z).toProbabilityMeasure
  rw [wassersteinOnePrimal_dirac_dirac_of_borel, edist_dist,
    wassersteinOnePrimal_comm (F.kernelProbability t₁ t₂ h₁₂ _)] at htri
  have hle := htri.trans ((add_le_add h₁W h₂W).trans_eq
    (ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _)).symm)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  linarith [Real.sqrt_mul (NNReal.coe_nonneg H) ((t₂ : ℝ) - t₁)]

section Sphere

open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere

/-- **Lemma 9.19(a) on the shrinking round sphere**, unconditional: for times `t₁ ≤ t₂ < 0`
there is `C` with `d_{W₁}(δ_{x(t₁)}, ν_{x;t₁}) ≤ C √(t₂ - t₁)` for the worldline of every point
`x = φ_{t₂}(p)`. Every hypothesis is discharged: the flow is `H₂`-concentrated, intrinsic and
over the left-open interval `(-∞, 0)`, and the curvature scale comes from
`sphereChart_exists_scale_curvDerivNorm_le`. -/
example {t₁ t₂ : Iio (0 : ℝ)} (h₁₂ : t₁ ≤ t₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : sphereChart.Carrier,
      wassersteinOnePrimal (Measure.dirac (sphereChart.slice ⟨t₁, t₁.2⟩ p)).toProbabilityMeasure
          (sphereFlow.kernelProbability t₁ t₂ h₁₂ (sphereChart.slice ⟨t₂, t₂.2⟩ p)) ≤
        ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) := by
  obtain ⟨ρ, hρ, hgeom⟩ := sphereChart_exists_scale_curvDerivNorm_le (t₁ := t₁) (t₂ := t₂) h₁₂ t₂.2
  obtain ⟨C, hC, hW⟩ := RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt 2
    (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (((t₂ : ℝ) - t₁) / ρ ^ 2)
  refine ⟨C, hC, fun p => ?_⟩
  have hT : (t₂ : ℝ) - t₁ ≤ ((t₂ : ℝ) - t₁) / ρ ^ 2 * ρ ^ 2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hρ.ne')]
  exact hW sphereFlow ordConnected_Iio forall_exists_lt_Iio isHConcentrated_sphereFlow
    isAlmostAlwaysIntrinsic_sphereFlow sphereChart rfl p t₁ t₂ t₁.2 t₂.2 h₁₂ hρ hT
    (hgeom p).1 (hgeom p).2

end Sphere

section OnePoint

/-- **Lemma 9.19(a) in dimension `0`, on `onePointChart`** (the `n = 0` branch, node Z0): on the
concrete `0`-dimensional chart `onePointChart` of the one-point flow over `ℝ`, every hypothesis
of `RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt` is discharged.
The scale `r` is chosen from the curvature value at the single point, so no curvature computation
is needed. From the consumer `rair3_onePoint` of the review R-AIR3. -/
example (H : ℝ≥0) (t₁ t₂ : (univ : Set ℝ)) (h₁₂ : t₁ ≤ t₂) (p : onePointChart.Carrier) :
    ∃ C : ℝ, 0 < C ∧
      wassersteinOnePrimal
          (Measure.dirac (onePointChart.slice ⟨t₁, trivial⟩ p)).toProbabilityMeasure
          ((onePoint (univ : Set ℝ)).kernelProbability t₁ t₂ h₁₂
            (onePointChart.slice ⟨t₂, trivial⟩ p)) ≤
        ENNReal.ofReal (C * Real.sqrt ((t₂ : ℝ) - t₁)) := by
  have : Subsingleton onePointChart.Carrier :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have : ∀ τ, Subsingleton ((onePoint (univ : Set ℝ)).Slice τ) :=
    fun _ => inferInstanceAs (Subsingleton PUnit.{1})
  set c := CheegerGromovCompactness.curvDerivNorm 0 (onePointChart.metric 0) p
  set r : ℝ := (Real.sqrt (|c| + 1))⁻¹ with hr_def
  have hc1 : 0 < |c| + 1 := by positivity
  have hr : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hc1)
  have hr2 : (r ^ 2)⁻¹ = |c| + 1 := by
    rw [hr_def, inv_pow, Real.sq_sqrt hc1.le, inv_inv]
  obtain ⟨C, hC, hW⟩ := RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt 0 H
    (((t₂ : ℝ) - t₁) / r ^ 2)
  have hT : (t₂ : ℝ) - t₁ ≤ ((t₂ : ℝ) - t₁) / r ^ 2 * r ^ 2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')]
  have hai : (onePoint (univ : Set ℝ)).IsAlmostAlwaysIntrinsic :=
    IsIntrinsic.isAlmostAlwaysIntrinsic fun _ => isLengthSpace_of_subsingleton
  have hcpt : IsCompact (closure {y | riemannianEDistOf (onePointChart.metric t₂) p y <
      ENNReal.ofReal r}) := Set.subsingleton_of_subsingleton.isCompact
  have hcurv : ∀ z ∈ StdParabolic.parabolicNbhd onePointChart.metric p t₂ r (-((t₂ : ℝ) - t₁)),
      CheegerGromovCompactness.curvDerivNorm 0 (onePointChart.metric z.1) z.2 ≤ (r ^ 2)⁻¹ := by
    intro z _
    have hz : CheegerGromovCompactness.curvDerivNorm 0 (onePointChart.metric z.1) z.2 = c := by
      rw [Subsingleton.elim z.2 p]
      rfl
    rw [hz, hr2]
    exact (le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨C, hC, hW (onePoint (univ : Set ℝ)) ordConnected_univ
    (fun t _ => ⟨t - 1, trivial, by linarith⟩) (onePoint_isHConcentrated _ H) hai onePointChart
    rfl p t₁ t₂ trivial trivial h₁₂ hr hT hcpt hcurv⟩

end OnePoint

/-!
## Mass concentration (corollary of Lemma 9.19(a))

Consumers of `RegularChart.exists_kernel_image_ball_ge_one_sub` (unconditional; requested for
P-918; not used by the accepted Proposition 9.18 route; available for Lemma 9.19(b)):

* at a fixed scale: for every `ρ > 0` and `ε > 0`, at all chart times `s < t` close enough to
  `t`, `ν_{x;s}(φ_s(B_{g'_s}(p, ρ))) ≥ 1 - ε`, i.e. the backward kernel of `x = φ_t(p)` is
  asymptotically carried by the chart image of any fixed chart ball;
* non-vacuity on the shrinking round sphere: every hypothesis is discharged, with `D` uniform in
  the time and the point.
-/

section MassConcentration

/-- **Consumer: the backward kernel concentrates in every fixed chart ball.** Under the
hypotheses of `RegularChart.exists_kernel_image_ball_ge_one_sub`, for every `ρ > 0` and `ε > 0`
there is `τ₁ > 0` with `ν_{x;s}(φ_s(B_{g'_s}(p, ρ))) ≥ 1 - ε` for every chart time
`s ∈ (t - τ₁, t)`: the radius `D √(t - s)` drops below `ρ`. -/
example {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hai : F.IsAlmostAlwaysIntrinsic) (φ : F.RegularChart) (p : φ.Carrier) (t₀ t : I)
    (h₀ : (t₀ : ℝ) ∈ φ.times) (ht : (t : ℝ) ∈ φ.times) (ht₀ : t₀ < t) {r : ℝ} (hr : 0 < r)
    (hT : (t : ℝ) - t₀ ≤ r ^ 2)
    (hcpt : IsCompact (closure {y | riemannianEDistOf (φ.metric t) p y < ENNReal.ofReal r}))
    (hcurv : ∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t r (-((t : ℝ) - t₀)),
      CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧
      ∀ (s : I) (hs : (s : ℝ) ∈ φ.times) (hst : s < t), (t : ℝ) - τ₁ < s →
        1 - ENNReal.ofReal ε ≤ F.kernel s t hst.le (φ.slice ⟨t, ht⟩ p)
          (φ.slice ⟨s, hs⟩ '' riemannianBallOf (φ.metric s) p ρ) := by
  obtain ⟨D, hD, hmass⟩ := RegularChart.exists_kernel_image_ball_ge_one_sub φ.dim H hε
  obtain ⟨τ₀, hτ₀, h⟩ :=
    hmass F hI hIl hH hai φ rfl p t₀ t h₀ ht ht₀ hr hT hcpt hcurv
  refine ⟨min τ₀ ((ρ / D) ^ 2), lt_min hτ₀ (by positivity), fun s hs hst hτ => ?_⟩
  have hst' : (s : ℝ) < t := hst
  have hτ₁ : (t : ℝ) - s < (ρ / D) ^ 2 := by linarith [min_le_right τ₀ ((ρ / D) ^ 2)]
  have hDρ : D * Real.sqrt ((t : ℝ) - s) ≤ ρ := by
    have h1 : Real.sqrt ((t : ℝ) - s) < ρ / D := (Real.sqrt_lt' (by positivity)).2 hτ₁
    calc D * Real.sqrt ((t : ℝ) - s) ≤ D * (ρ / D) := by gcongr
      _ = ρ := by field_simp
  refine (h s hs hst (by linarith [min_le_left τ₀ ((ρ / D) ^ 2)])).trans
    (measure_mono (image_mono fun y hy => ?_))
  exact lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hDρ)

open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere in
/-- **Mass concentration on the shrinking round sphere**, unconditional: for every `ε > 0` there
is `D > 0` such that for every time `t < 0` and point `p` there is `τ₀ > 0` with
`ν_{x;s}(φ_s(B_{g'_s}(p, D √(t - s)))) ≥ 1 - ε` for `x = φ_t(p)` and `t - τ₀ < s < t`. The chart
scale comes from `sphereChart_exists_scale_curvDerivNorm_le` on `[t - 1, t]`, and the window
starts at `t₀ = max(t - 1, t - ρ²)`. -/
example {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (t : Iio (0 : ℝ)) (p : sphereChart.Carrier), ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ (s : Iio (0 : ℝ)) (hst : s < t), (t : ℝ) - τ₀ < s →
        1 - ENNReal.ofReal ε ≤
          sphereFlow.kernel s t hst.le (sphereChart.slice ⟨t, t.2⟩ p)
            (sphereChart.slice ⟨s, s.2⟩ ''
              riemannianBallOf (sphereChart.metric s) p (D * Real.sqrt ((t : ℝ) - s))) := by
  obtain ⟨D, hD, hmass⟩ := RegularChart.exists_kernel_image_ball_ge_one_sub 2
    (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) hε
  refine ⟨D, hD, fun t p => ?_⟩
  obtain ⟨ρ, hρ, hgeom⟩ :=
    sphereChart_exists_scale_curvDerivNorm_le (t₁ := (t : ℝ) - 1) (by linarith) t.2
  have ht0 : (t : ℝ) < 0 := t.2
  have hmax : max ((t : ℝ) - 1) ((t : ℝ) - ρ ^ 2) < 0 := max_lt (by linarith) (by nlinarith)
  obtain ⟨t₀, ht₀def⟩ : ∃ t₀ : Iio (0 : ℝ), (t₀ : ℝ) = max ((t : ℝ) - 1) ((t : ℝ) - ρ ^ 2) :=
    ⟨⟨_, hmax⟩, rfl⟩
  have ht₀' : (t₀ : ℝ) < t := by
    rw [ht₀def]
    exact max_lt (by linarith) (by nlinarith)
  have ht₀ : t₀ < t := ht₀'
  have hT : (t : ℝ) - t₀ ≤ ρ ^ 2 := by
    rw [ht₀def]
    linarith [le_max_right ((t : ℝ) - 1) ((t : ℝ) - ρ ^ 2)]
  have hcurv : ∀ z ∈ StdParabolic.parabolicNbhd sphereChart.metric p t ρ (-((t : ℝ) - t₀)),
      CheegerGromovCompactness.curvDerivNorm 0 (sphereChart.metric z.1) z.2 ≤ (ρ ^ 2)⁻¹ := by
    intro z hz
    refine (hgeom p).2 z ⟨?_, hz.2⟩
    have h := hz.1
    have h1 : (t : ℝ) - 1 ≤ t₀ := ht₀def ▸ le_max_left _ _
    rw [mem_uIcc] at h ⊢
    right
    rcases h with h | h <;> constructor <;> linarith [h.1, h.2]
  exact hmass sphereFlow ordConnected_Iio forall_exists_lt_Iio isHConcentrated_sphereFlow
    isAlmostAlwaysIntrinsic_sphereFlow sphereChart rfl p t₀ t t₀.2 t.2 ht₀ hρ hT
    (hgeom p).1 hcurv |>.imp fun _ h => ⟨h.1, fun s hst => h.2 s s.2 hst⟩

end MassConcentration

end Bamler.MetricFlow

end
