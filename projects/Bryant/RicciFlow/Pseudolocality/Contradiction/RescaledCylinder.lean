/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Contradiction.SelectedCounterexample
import RicciFlow.Pseudolocality.Theorems.Scaling
import RicciFlow.Geometry.Flow.RicciFlow.ParabolicScaling
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts

/-!
# The normalized actual selected cylinder

Use the exact shared rescaled metric definition. The pole has curvature one,
the fixed terminal ball has radius A/10, and the closed backward interval is
[-alpha/2,0]. No kernel is selected or constructed by these geometric laws.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry RicciFlow.Geometry.Flow
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Pseudolocality.Contradiction

/-- The selected actual curvature scale is strictly positive. -/
theorem SelectedCounterexample.Q_pos {n : ℕ} {a δ e α A : ℝ}
    {c : CompleteCounterexample.{u} n a δ e} (s : SelectedCounterexample c α A) :
    0 < s.Q := (by positivity : 0 ≤ 1 / e ^ 2).trans_lt s.Q_lower

/-- Exact geometric rescaling of the proved selected cylinder, including source
endpoint regularity, complete slices and the individual global curvature bound. -/
theorem SelectedCounterexample.rescaled_cylinder {n : ℕ} {a δ e α A : ℝ}
    {c : CompleteCounterexample.{u} n a δ e} (s : SelectedCounterexample c α A)
    (hα : 0 < α) :
    let ĝ := rescaledMetricFamily c.g s.Q s.Q_pos s.time
    IsRicciFlowOn ĝ (Icc (-α / 2) 0) ∧
      (∀ t ∈ Icc (-α / 2) 0, RiemannianMetricComplete (ĝ t)) ∧
      UniformCurvatureBound ĝ (Icc (-α / 2) 0) ∧
      curvatureNorm (ĝ 0) s.point = 1 ∧
      ∀ x ∈ riemannianClosedBallOf (ĝ 0) s.point (A / 10),
        ∀ t ∈ Icc (-α / 2) 0, curvatureNorm (ĝ t) x ≤ 4 := by
  let ĝ := rescaledMetricFamily c.g s.Q s.Q_pos s.time
  have hQ := s.Q_pos
  have htime : s.time ≤ c.duration ^ 2 :=
    s.time_mem.2.trans (pow_le_pow_left₀ s.duration_pos.le s.duration_le 2)
  have hgap : α / (2 * s.Q) < s.time := (div_lt_iff₀ (by positivity)).mpr (by
    nlinarith only [s.large, hα])
  have hback : ∀ t ∈ Icc (-α / 2) 0,
      s.time + t / s.Q ∈ Icc (s.time - α / (2 * s.Q)) s.time := by
    intro t ht
    have hlo := div_le_div_of_nonneg_right ht.1 hQ.le
    have hhi := div_le_div_of_nonneg_right ht.2 hQ.le
    have heq : (-α / 2) / s.Q = -(α / (2 * s.Q)) := by ring
    rw [heq] at hlo
    simp only [zero_div] at hhi
    constructor <;> linarith
  have hdom : Icc (-α / 2) 0 ⊆
      (fun t => s.time + t / s.Q) ⁻¹' Icc 0 (c.duration ^ 2) := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := hback t ht
    exact ⟨by linarith, hhi.trans htime⟩
  have hbound := c.curvature_bound.parabolic s.Q hQ s.time
  obtain ⟨C, hC, hCbound⟩ := hbound
  refine ⟨(c.flow.parabolic s.Q hQ s.time).mono hdom, ?_,
    ⟨C, hC, fun t ht x => hCbound t (hdom ht) x⟩, ?_, ?_⟩
  · intro t ht
    exact (c.complete _ (hdom ht)).scaleMetric s.Q hQ
  · change Real.sqrt _ = 1
    dsimp only [rescaledMetricFamily]
    rw [RicciFlow.Geometry.Curvature.rmNorm_scaleMetric]
    change s.Q⁻¹ * curvatureNorm (c.g (s.time + 0 / s.Q)) s.point = 1
    rw [zero_div, add_zero, ← s.Q_eq]
    exact inv_mul_cancel₀ hQ.ne'
  · intro x hx t ht
    have hball : x ∈ riemannianClosedBallOf (c.g s.time) s.point
        (A / (10 * Real.sqrt s.Q)) := by
      have heq : Real.sqrt s.Q * (A / (10 * Real.sqrt s.Q)) = A / 10 := by
        field_simp
      have h := riemannianClosedBallOf_scaleMetric s.Q hQ (c.g s.time) s.point
        (A / (10 * Real.sqrt s.Q))
      rw [heq] at h
      simpa only [ĝ, rescaledMetricFamily, zero_div, add_zero, h] using hx
    have hb := s.cylinder x hball _ (hback t ht)
    change Real.sqrt _ ≤ 4
    dsimp only [rescaledMetricFamily]
    rw [RicciFlow.Geometry.Curvature.rmNorm_scaleMetric]
    calc
      s.Q⁻¹ * curvatureNorm (c.g (s.time + t / s.Q)) x ≤ s.Q⁻¹ * (4 * s.Q) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hQ.le)
      _ = 4 := by field_simp

end RicciFlow.Pseudolocality.Contradiction
