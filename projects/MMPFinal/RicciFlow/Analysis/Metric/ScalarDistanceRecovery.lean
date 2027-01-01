/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Scalar distance recovery along selected steps

Real-valued distance to the initial point is Lipschitz and absolutely continuous.
Its derivative is controlled by any selected sequence of positive shrinking steps.
The fundamental theorem of calculus then controls endpoint distance. This argument
does not assume existence of a metric derivative of the target-valued curve.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal
namespace Metric
/-- Integrate the scalar distance derivative along a Lipschitz curve. -/
theorem dist_endpoints_le_of_ae_deriv_distance
    {Z : Type*} [PseudoMetricSpace Z] {γ : ℝ → Z} {C : ℝ≥0}
    (hγ : LipschitzWith C γ) {a b K : ℝ} (hab : a ≤ b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      deriv (fun s => dist (γ a) (γ s)) t ≤ K) :
    dist (γ a) (γ b) ≤ K * (b - a) := by
  have hr : LipschitzWith C (fun s => dist (γ a) (γ s)) := by
    simpa only [one_mul, Function.comp_def] using (LipschitzWith.dist_right (γ a)).comp hγ
  have hac := hr.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := b)
  have hi := intervalIntegral.integral_mono_ae_restrict hab
    hac.intervalIntegrable_deriv (intervalIntegrable_const (c := K)) hderiv
  rw [hac.integral_deriv_eq_sub] at hi
  simpa only [dist_self, sub_zero, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hi

/-- A signed distance-to-basepoint quotient is bounded by the step distance quotient. -/
theorem signed_distance_quotient_le
    {Z : Type*} [PseudoMetricSpace Z] (γ : ℝ → Z) (p : Z)
    (a : ℝ) {t : ℝ} (ht : 0 < t) :
    (dist p (γ (a + t)) - dist p (γ a)) / t ≤ dist (γ a) (γ (a + t)) / t := by
  apply div_le_div_of_nonneg_right _ ht.le
  have h := dist_triangle p (γ a) (γ (a + t))
  linarith

/-- Differentiability controls every eventually positive shrinking clock. -/
theorem tendsto_signed_distance_quotient
    {Z : Type*} [PseudoMetricSpace Z] (γ : ℝ → Z) (p : Z) (a : ℝ)
    (hd : DifferentiableAt ℝ (fun s => dist p (γ s)) a)
    {J : Type*} {f : Filter J} {t : J → ℝ}
    (ht : Tendsto t f (nhds 0)) (htpos : ∀ᶠ i in f, 0 < t i) :
    Tendsto (fun i => (dist p (γ (a + t i)) - dist p (γ a)) / t i)
      f (nhds (deriv (fun s => dist p (γ s)) a)) := by
  have htw : Tendsto t f (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, htpos⟩
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, Function.comp_def] using
    hd.hasDerivAt.tendsto_slope_zero_right.comp htw
/-- Arbitrarily sharp step bounds along selected positive sequences tending to zero.
The sequence may depend on the tolerance; no metric derivative is assumed. -/
def HasSelectedStepBound {Z : Type*} [PseudoMetricSpace Z]
    (γ : ℝ → Z) (a K : ℝ) : Prop :=
  ∀ η > 0, ∃ t : ℕ → ℝ,
    Tendsto t atTop (nhds 0) ∧ (∀ᶠ i in atTop, 0 < t i) ∧
      (∀ᶠ i in atTop, dist (γ a) (γ (a + t i)) / t i ≤ K + η)

/-- Selected shrinking steps bound any differentiable scalar distance observable. -/
theorem deriv_distance_le_of_selected_steps
    {Z : Type*} [PseudoMetricSpace Z] (γ : ℝ → Z) (p : Z) (a : ℝ) {K : ℝ}
    (hd : DifferentiableAt ℝ (fun s => dist p (γ s)) a)
    (hsteps : HasSelectedStepBound γ a K) :
    deriv (fun s => dist p (γ s)) a ≤ K := by
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨t, ht, htpos, hb⟩ := hsteps η hη
  apply le_of_tendsto (tendsto_signed_distance_quotient γ p a hd ht htpos)
  filter_upwards [htpos, hb] with i hti hbi
  exact (signed_distance_quotient_le γ p a hti).trans hbi

/-- Almost-everywhere selected step bounds control the endpoints of a Lipschitz curve. -/
theorem dist_endpoints_le_of_ae_selected_steps
    {Z : Type*} [PseudoMetricSpace Z] {γ : ℝ → Z} {C : ℝ≥0}
    (hγ : LipschitzWith C γ) {a b K : ℝ} (hab : a ≤ b)
    (hsteps : ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasSelectedStepBound γ t K) :
    dist (γ a) (γ b) ≤ K * (b - a) := by
  apply dist_endpoints_le_of_ae_deriv_distance hγ hab
  have hr : LipschitzWith C (fun s => dist (γ a) (γ s)) := by
    simpa only [one_mul, Function.comp_def] using (LipschitzWith.dist_right (γ a)).comp hγ
  filter_upwards [hsteps, ae_restrict_of_ae hr.ae_differentiableAt_real] with t ht hd
  exact deriv_distance_le_of_selected_steps γ (γ a) t hd ht
end Metric

