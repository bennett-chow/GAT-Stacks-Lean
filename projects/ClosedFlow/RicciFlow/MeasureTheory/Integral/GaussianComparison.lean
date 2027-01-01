/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.GaussianTail
import RicciFlow.MeasureTheory.Integral.MassSelection

/-!
# Integral power comparison from a Gaussian profile

A measure with a sufficiently strong Gaussian tail can be compared with any
measure giving definite mass to a bounded set. The Gaussian profile is allowed
an additional weight with at most linear growth and a local upper bound on
the positive-mass comparison set. The nonpositive case remains a corollary.
These are metric-measure inputs to Bamler III `Prop_inheriting_bounds`.
-/

universe u

namespace MeasureTheory

open Real Metric
open scoped ENNReal NNReal

/-- A local upper weight bound on the positive-mass comparison set gives
the exact exponential coefficient, without a global upper weight bound. -/
theorem integral_gaussian_profile_power_comparison_of_upper_bound
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] {z : X} {s : Set X} {w N : X → ℝ}
    {l m C0 A B U : ℝ} (hl : 0 ≤ l) (hm : 0 < m) (hC0 : 0 ≤ C0)
    (hw : Continuous w) (hN : Continuous N) (hNupper : ∀ p ∈ s, N p ≤ U)
    (hNlower : ∀ x, -N x ≤ B + A * dist x z) (hmass : m ≤ μ.real s)
    (hμ : Integrable (fun x ↦ exp (-(w x) ^ 2 - N x)) μ)
    (hpoint : ∀ p ∈ s,
      Integrable (fun x ↦ exp (-(w x) ^ 2 + A * dist x z)) ν ∧
      (∫ x, exp (-(w x) ^ 2 + A * dist x z) ∂ν) ≤ C0 * exp (-l * (w p) ^ 2)) :
    Integrable (fun x ↦ exp (-(w x) ^ 2 - N x)) ν ∧
      (∫ x, exp (-(w x) ^ 2 - N x) ∂ν) ≤
        (exp (B + l * U) * C0 / m ^ l) * (∫ x, exp (-(w x) ^ 2 - N x) ∂μ) ^ l := by
  let C := exp (B + l * U) * C0 / m ^ l
  let F := fun x ↦ exp (-(w x) ^ 2 - N x)
  let G := fun x ↦ exp (-(w x) ^ 2 + A * dist x z)
  obtain ⟨p, hp, hFp⟩ := exists_mem_le_integral_div_of_mass_le hm hmass hμ
    (fun _ ↦ exp_nonneg _)
  obtain ⟨hGi, hGb⟩ := hpoint p hp
  have hdom (x : X) : F x ≤ exp B * G x := by
    rw [← exp_add]
    apply exp_monotone
    linarith only [hNlower x]
  have hFi : Integrable F ν :=
    (hGi.const_mul (exp B)).mono'
      (((hw.pow 2).neg.sub hN).rexp.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact hdom x))
  have hIp : exp (-(w p) ^ 2) ≤ exp U * ((∫ x, F x ∂μ) / m) := by
    calc
      _ ≤ exp U * F p := by
        rw [← exp_add]
        apply exp_monotone
        linarith only [hNupper p hp]
      _ ≤ _ := mul_le_mul_of_nonneg_left hFp (exp_pos _).le
  refine ⟨hFi, ?_⟩
  calc
    (∫ x, F x ∂ν) ≤ ∫ x, exp B * G x ∂ν :=
      integral_mono hFi (hGi.const_mul (exp B)) hdom
    _ = exp B * ∫ x, G x ∂ν := integral_const_mul _ _
    _ ≤ exp B * (C0 * exp (-l * (w p) ^ 2)) :=
      mul_le_mul_of_nonneg_left hGb (exp_pos _).le
    _ = (exp B * C0) * (exp (-(w p) ^ 2)) ^ l := by
      rw [← exp_mul, mul_assoc,
        show -(w p) ^ 2 * l = -l * (w p) ^ 2 by ring]
    _ ≤ (exp B * C0) * (exp U * ((∫ x, F x ∂μ) / m)) ^ l :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (exp_pos _).le hIp hl)
        (mul_nonneg (exp_pos _).le hC0)
    _ = C * (∫ x, F x ∂μ) ^ l := by
      rw [mul_rpow (exp_pos _).le
        (div_nonneg (integral_nonneg (fun _ ↦ exp_nonneg _)) hm.le),
        div_rpow (integral_nonneg (fun _ ↦ exp_nonneg _)) hm.le, ← exp_mul]
      dsimp [C]
      rw [exp_add]
      rw [mul_comm l U]
      ring

/-- A Gaussian bound valid at every point of a positive-mass comparison set
controls the weighted integral by a power of the other weighted integral. -/
theorem integral_gaussian_profile_power_comparison
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] {z : X} {s : Set X} {w N : X → ℝ}
    {l m C0 A B : ℝ} (hl : 0 ≤ l) (hm : 0 < m) (hC0 : 0 ≤ C0)
    (hw : Continuous w) (hN : Continuous N) (hN0 : ∀ x, N x ≤ 0)
    (hNlower : ∀ x, -N x ≤ B + A * dist x z) (hmass : m ≤ μ.real s)
    (hμ : Integrable (fun x ↦ exp (-(w x) ^ 2 - N x)) μ)
    (hpoint : ∀ p ∈ s,
      Integrable (fun x ↦ exp (-(w x) ^ 2 + A * dist x z)) ν ∧
      (∫ x, exp (-(w x) ^ 2 + A * dist x z) ∂ν) ≤ C0 * exp (-l * (w p) ^ 2)) :
    Integrable (fun x ↦ exp (-(w x) ^ 2 - N x)) ν ∧
      (∫ x, exp (-(w x) ^ 2 - N x) ∂ν) ≤
        (exp B * C0 / m ^ l) * (∫ x, exp (-(w x) ^ 2 - N x) ∂μ) ^ l := by
  simpa only [mul_zero, add_zero] using
    integral_gaussian_profile_power_comparison_of_upper_bound (U := 0) hl hm hC0 hw hN
      (fun p _ ↦ hN0 p) hNlower hmass hμ hpoint

/-- Uniform power comparison of weighted Gaussian profiles. Integrability for
the first measure is supplied; integrability for the tail-controlled measure
is a conclusion. The constant is chosen before the space and both measures. -/
theorem exists_integral_gaussian_profile_power_comparison
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (c : ℝ≥0) (hc : 0 < c)
    {D A K m : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hK : 0 < K) (hm : 0 < m) (B : ℝ) :
    ∃ C > 0, ∀ (X : Type u) [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X],
      ∀ (μ ν : Measure X) [IsFiniteMeasure μ] (z : X) (s : Set X) (w N : X → ℝ),
      LipschitzWith c w → (∀ x, 0 ≤ w x) → Continuous N → (∀ x, N x ≤ 0) →
      (∀ x, -N x ≤ B + A * dist x z) → m ≤ μ.real s →
      (∀ p ∈ s, dist p z ≤ D) →
      (∀ j : ℕ, ν (ball z j)ᶜ ≤ ENNReal.ofReal
        (K * exp (-2 * (l / (1 - l)) * ((c : ℝ) * j) ^ 2))) →
      Integrable (fun x ↦ exp (-(w x) ^ 2 - N x)) μ →
      Integrable (fun x ↦ exp (-(w x) ^ 2 - N x)) ν ∧
      (∫ x, exp (-(w x) ^ 2 - N x) ∂ν) ≤
        C * (∫ x, exp (-(w x) ^ 2 - N x) ∂μ) ^ l := by
  obtain ⟨C0, hC0, htailBound⟩ := exists_integral_exp_sq_le_of_gaussian_tail_uniform.{u}
    hl0 hl1 c hc hD hA hK
  let C := exp B * C0 / m ^ l
  refine ⟨C, div_pos (mul_pos (exp_pos _) hC0) (rpow_pos_of_pos hm _), ?_⟩
  intro X _ _ _ μ ν _ z s w N hw hw0 hN hN0 hNlower hmass hs htail hμ
  exact integral_gaussian_profile_power_comparison hl0.le hm hC0.le
    hw.continuous hN hN0 hNlower hmass hμ
    (fun p hp ↦ htailBound X ν z p w hw hw0 (hs p hp) htail)

end MeasureTheory
