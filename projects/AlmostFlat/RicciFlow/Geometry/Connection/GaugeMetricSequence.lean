/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.GaugeMetric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # Uniform metric bounds for successive actual gauges

Each change is measured in its current metric. The finite bounds retain the
actual sum of changes, and summability gives a fixed comparison with the
initial metric. No convergence or pre-existing comparison is assumed.
-/

noncomputable section
open Bundle Finset
open scoped Manifold ContDiff
namespace DifferentialGeometry

private theorem gauge_factor_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    Real.exp (-4 * r) ≤ (1 - r) ^ 2 ∧ (1 + r) ^ 2 ≤ Real.exp (2 * r) := by
  have hp : 0 < 1 - r := by linarith
  have hi : (1 - r)⁻¹ ≤ 1 + 2 * r := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith
  have hl : Real.exp (-2 * r) ≤ 1 - r :=
    (Real.le_log_iff_exp_le hp).mp (by linarith [Real.one_sub_inv_le_log_of_pos hp])
  have hu : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  constructor
  · calc
      Real.exp (-4 * r) = Real.exp (-2 * r) * Real.exp (-2 * r) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ (1 - r) * (1 - r) := mul_self_le_mul_self (Real.exp_pos _).le hl
      _ = _ := (pow_two _).symm
  · calc
      (1 + r) ^ 2 ≤ Real.exp r * Real.exp r := by
        rw [pow_two]
        exact mul_self_le_mul_self (by linarith) hu
      _ = Real.exp (2 * r) := by rw [← Real.exp_add]; congr 1; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Explicit finite cumulative bounds for metrics obtained by the actual
successive gauges, measured at each stage in that stage's metric. -/
theorem SmoothRiemannianMetric.gaugeMetric_sequence_bounds
    (g : ℕ → SmoothRiemannianMetric I M)
    (φ : ℕ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ n x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (hg : ∀ n, g (n + 1) = (g n).gaugeMetric (φ n) (hφ n))
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 0 ≤ δ n) (hδ : ∀ n, δ n ≤ 1 / 2)
    (hsmall : ∀ n x v,
      Real.sqrt ((g n).inner x (φ n x v - v) (φ n x v - v)) ≤
        δ n * Real.sqrt ((g n).inner x v v)) (n : ℕ) (x : M) (v : TangentSpace I x) :
    Real.exp (-4 * ∑ i ∈ range n, δ i) * (g 0).inner x v v ≤ (g n).inner x v v ∧
      (g n).inner x v v ≤ Real.exp (2 * ∑ i ∈ range n, δ i) * (g 0).inner x v v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := (g n).gaugeMetric_inner_bounds (φ n) (hφ n)
      (show δ n < 1 by linarith [hδ n]) x (hsmall n x) v
    rw [← hg n] at hstep
    obtain ⟨hl, hu⟩ := gauge_factor_bounds (hδ0 n) (hδ n)
    have hn := metric_inner_self_nonneg (g n) x v
    constructor
    · calc
        Real.exp (-4 * ∑ i ∈ range (n + 1), δ i) * (g 0).inner x v v =
            Real.exp (-4 * δ n) *
              (Real.exp (-4 * ∑ i ∈ range n, δ i) * (g 0).inner x v v) := by
          rw [sum_range_succ, mul_add, Real.exp_add]
          ring
        _ ≤ Real.exp (-4 * δ n) * (g n).inner x v v :=
          mul_le_mul_of_nonneg_left ih.1 (Real.exp_pos _).le
        _ ≤ (1 - δ n) ^ 2 * (g n).inner x v v := mul_le_mul_of_nonneg_right hl hn
        _ ≤ (g (n + 1)).inner x v v := hstep.1
    · calc
        (g (n + 1)).inner x v v ≤ (1 + δ n) ^ 2 * (g n).inner x v v := hstep.2
        _ ≤ Real.exp (2 * δ n) * (g n).inner x v v := mul_le_mul_of_nonneg_right hu hn
        _ ≤ Real.exp (2 * δ n) *
            (Real.exp (2 * ∑ i ∈ range n, δ i) * (g 0).inner x v v) :=
          mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le
        _ = Real.exp (2 * ∑ i ∈ range (n + 1), δ i) * (g 0).inner x v v := by
          rw [sum_range_succ, mul_add, Real.exp_add]
          ring

/-- Summable gauge changes yield one fixed metric comparison at every stage. -/
theorem SmoothRiemannianMetric.gaugeMetric_sequence_uniform_bounds
    (g : ℕ → SmoothRiemannianMetric I M)
    (φ : ℕ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ n x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (hg : ∀ n, g (n + 1) = (g n).gaugeMetric (φ n) (hφ n))
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 0 ≤ δ n) (hδ : ∀ n, δ n ≤ 1 / 2)
    (hsmall : ∀ n x v,
      Real.sqrt ((g n).inner x (φ n x v - v) (φ n x v - v)) ≤
        δ n * Real.sqrt ((g n).inner x v v))
    (hsum : Summable δ) {η : ℝ} (hη : ∑' i, δ i ≤ η)
    (n : ℕ) (x : M) (v : TangentSpace I x) :
    Real.exp (-4 * η) * (g 0).inner x v v ≤ (g n).inner x v v ∧
      (g n).inner x v v ≤ Real.exp (2 * η) * (g 0).inner x v v := by
  obtain ⟨hl, hu⟩ := SmoothRiemannianMetric.gaugeMetric_sequence_bounds
    g φ hφ hg δ hδ0 hδ hsmall n x v
  have hs := (hsum.sum_le_tsum (range n) (fun i _ => hδ0 i)).trans hη
  have hv := metric_inner_self_nonneg (g 0) x v
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hv).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hv)⟩

end DifferentialGeometry
