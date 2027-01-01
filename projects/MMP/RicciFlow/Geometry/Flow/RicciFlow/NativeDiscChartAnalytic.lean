/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscDivisorProduct

/-! # Complex Taylor series for the projection charts -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- On an open subset of a complex normed space, the
infinitely complex differentiable chart maps admit locally
convergent Fréchet series. -/
def nativeDiscChartAnalyticContract : Prop :=
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : E → F) (U : Set E), IsOpen U →
      (∀ x ∈ U, ContDiffAt ℂ ∞ f x) → AnalyticOnNhd ℂ f U

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma disc_higher_bound (f : E → F) (x : E) (R C d : ℝ) (hd : 0 < d)
    (hf : ∀ y ∈ closedBall x R, ContDiffAt ℂ ∞ f y ∧ ‖f y‖ ≤ C) (n : ℕ) :
    ∀ y : E, dist y x + n * d ≤ R →
      ‖iteratedFDeriv ℂ n f y‖ ≤ C * (2 / d) ^ n := by
  induction n with
  | zero =>
    intro y hy
    simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    exact (hf y (mem_closedBall.mpr (by simpa using hy))).2
  | succ n ih =>
    intro y hy
    rw [Nat.cast_succ, add_mul, one_mul] at hy
    have h (z : E) (hz : z ∈ ball y d) : dist z x + n * d ≤ R := by
      linarith only [mem_ball.mp hz, dist_triangle z y x, hy]
    have h₁ : DifferentiableOn ℂ (iteratedFDeriv ℂ n f) (ball y d) := by
      intro z hz
      have hmem := mem_closedBall.mpr
        ((le_add_of_nonneg_right (by positivity : 0 ≤ (n : ℝ) * d)).trans (h z hz))
      exact ((hf z hmem).1.differentiableAt_iteratedFDeriv (m := n)
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).differentiableWithinAt
    have h₂ : MapsTo (iteratedFDeriv ℂ n f) (ball y d)
        (closedBall (iteratedFDeriv ℂ n f y) (2 * (C * (2 / d) ^ n))) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm_sub, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (ih z (h z hz))
        (ih y (h y (mem_ball_self hd))))
    rw [← norm_fderiv_iteratedFDeriv]
    refine (Complex.norm_fderiv_le_div_of_mapsTo_ball h₁ h₂ hd).trans_eq ?_
    ring

private def disc_series (f : E → F) (x : E) : FormalMultilinearSeries ℂ E F :=
  fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x

private lemma disc_radius (f : E → F) (x : E) (R C : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (hf : ∀ y ∈ closedBall x R, ContDiffAt ℂ ∞ f y ∧ ‖f y‖ ≤ C)
    (r : ℝ≥0) (hr : (r : ℝ) = R / (2 * Real.exp 1)) :
    (r : ℝ≥0∞) ≤ (disc_series f x).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ C
  intro n
  simp only [disc_series, norm_smul, norm_inv, Complex.norm_natCast, hr]
  by_cases hn : n = 0
  · subst n
    simpa [norm_iteratedFDeriv_zero] using (hf x (mem_closedBall_self hR.le)).2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hb := disc_higher_bound f x R C (R / n) (by positivity) hf n x (by
    rw [dist_self, zero_add, mul_div_cancel₀ _ hn'.ne'])
  have he := Real.pow_div_factorial_le_exp n hn'.le n
  rw [show Real.exp n = Real.exp 1 ^ n by simp] at he
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)) (by positivity)).trans ?_
  calc
    _ = C * (((n : ℝ) ^ n / n.factorial) / Real.exp 1 ^ n) := by
      rw [mul_assoc, mul_assoc C, ← mul_pow]
      have heq : 2 / (R / (n : ℝ)) * (R / (2 * Real.exp 1)) = n / Real.exp 1 := by
        field_simp
      rw [heq, div_pow]
      ring
    _ ≤ C := mul_le_of_le_one_right hC ((div_le_one (by positivity)).mpr he)

private lemma disc_directional_jet (f : E → F) (x v : E) (R : ℝ) (hR : 0 < R)
    (hf : ∀ y ∈ closedBall x R, ContDiffAt ℂ ∞ f y) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => f (x + z • v)) 0 =
      iteratedFDeriv ℂ n f x (fun _ => v) := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ v
  let g := fun y => f (x + y)
  have hg : ContDiffOn ℂ ∞ g (ball (0 : E) R) := by
    intro y hy
    have h : x + y ∈ closedBall x R := by
      simpa [mem_closedBall] using (mem_ball.mp hy).le
    exact ((hf _ h).comp y (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  have hs : IsOpen (L ⁻¹' ball (0 : E) R) := isOpen_ball.preimage L.continuous
  have hx : L 0 ∈ ball (0 : E) R := by simpa using hR
  have he := L.iteratedFDerivWithin_comp_right hg isOpen_ball.uniqueDiffOn
    hs.uniqueDiffOn hx (i := n) (by simp)
  rw [iteratedFDerivWithin_of_isOpen n hs (show (0 : ℂ) ∈ L ⁻¹' ball (0 : E) R from hx),
    iteratedFDerivWithin_of_isOpen n isOpen_ball hx] at he
  change iteratedFDeriv ℂ n (g ∘ L) 0 (fun _ => 1) = _
  rw [he, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [g, L, iteratedFDeriv_comp_add_left]

private lemma disc_line_expansion [CompleteSpace F] (f : E → F) (x v : E)
    (R : ℝ) (hR : 0 < R) (hf : ∀ y ∈ closedBall x R, ContDiffAt ℂ ∞ f y)
    (hv : 2 * ‖v‖ ≤ R) :
    HasSum (fun n => disc_series f x n fun _ => v) (f (x + v)) := by
  let g := fun z : ℂ => f (x + z • v)
  have hg : DifferentiableOn ℂ g (ball 0 2) := by
    intro z hz
    have hm : x + z • v ∈ closedBall x R := by
      rw [mem_closedBall, dist_self_add_left, norm_smul]
      exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg _)).trans hv
    have hl : DifferentiableAt ℂ (fun w : ℂ => x + w • v) z := by fun_prop
    exact (((hf _ hm).differentiableAt (by simp)).comp z hl).differentiableWithinAt
  have ha := Complex.hasSum_taylorSeries_on_ball hg
    (show (1 : ℂ) ∈ ball 0 2 by simp)
  simpa only [g, sub_zero, one_pow, one_smul, disc_directional_jet f x v R hR hf,
    disc_series, smul_apply] using ha

/-- Bound the full multilinear coefficients by iterating
Schwarz on nested balls. Identify their diagonal series on
each complex line inside the common radius. -/
theorem native_disc_chart_analytic : nativeDiscChartAnalyticContract := by
  intro E F _ _ _ _ _ f U hu hf x hx
  let C := ‖f x‖ + 1
  have hb : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ‖f y‖ ≤ C :=
    Filter.Eventually.and (hu.eventually_mem hx) (((hf x hx).continuousAt.norm.eventually
      (ge_mem_nhds (show ‖f x‖ < C from lt_add_one _))))
  obtain ⟨R, hR, h⟩ := nhds_basis_closedBall.mem_iff.mp hb
  have hh (y) (hy : y ∈ closedBall x R) := hf y (h hy).1
  let r : ℝ≥0 := ⟨R / (2 * Real.exp 1), by positivity⟩
  have hr : 0 < r := by change 0 < R / (2 * Real.exp 1); positivity
  refine ⟨disc_series f x, r, disc_radius f x R C hR (by unfold C; positivity)
    (fun y hy => ⟨hh y hy, (h hy).2⟩) r rfl, by exact_mod_cast hr, ?_⟩
  intro v hv
  rw [Metric.eball_coe, mem_ball_zero_iff] at hv
  apply disc_line_expansion f x v R hR hh
  have ht := (le_div_iff₀ (by positivity : 0 < 2 * Real.exp 1)).mp hv.le
  calc
    _ ≤ 2 * ‖v‖ * Real.exp 1 :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr zero_le_one)
    _ ≤ R := by linarith only [ht]

end DifferentialGeometry.PDE.RicciFlow
end
