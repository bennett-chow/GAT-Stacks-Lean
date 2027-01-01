/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.InitialRescaling
import RicciFlow.Geometry.Flow.RicciFlow.InitialBallCurvature

/-!
# Recovering the requested moving ball from buffered initial-ball control

The time window is the minimum of the actual duration and the universal
squared scale. The original radius is never adjusted to the duration.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature RicciFlow.Geometry.Flow
open scoped Manifold ContDiff
namespace RicciFlow.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- A buffered initial-ball estimate gives exactly the unit-radius moving-ball
contract, including zero and the actual minimum terminal time. -/
theorem curvatureVolumeEstimate_of_buffered_initial_cap
    {g : ℝ → SmoothRiemannianMetric I M} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hg : IsRicciFlowOn g (Icc 0 (min T (ε ^ 2)))) (p : M)
    (hcap : ∀ t ∈ Icc 0 (min T (ε ^ 2)),
      ∀ x ∈ riemannianBallOf (g 0) p (Real.exp ((Module.finrank ℝ E : ℝ) ^ 2) * ε),
        curvatureNorm (g t) x ≤ 1 / ε ^ 2) :
    CurvatureVolumeEstimate g p 0 T 1 ε := by
  let b := min T (ε ^ 2)
  have hb : 0 < b := lt_min hT (sq_pos_of_pos hε)
  let D := RealTimeInterval.closed 0 b hb.le
  let S : SolutionOn (I := I) (M := M) D := { base.metric := g }
  have hS : IsSolutionOn S := hg.isSolutionOn (uniqueDiffOn_Icc hb)
  have hcoef : (Module.finrank ℝ E : ℝ) ^ 2 * (1 / ε ^ 2) * b ≤
      (Module.finrank ℝ E : ℝ) ^ 2 := by
    have hh : (1 / ε ^ 2) * b ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left (min_le_right T (ε ^ 2))
        (by positivity : 0 ≤ 1 / ε ^ 2)
      simpa only [one_div, inv_mul_cancel₀ (pow_ne_zero 2 hε.ne')] using hh
    nlinarith only [mul_le_mul_of_nonneg_left hh
      (sq_nonneg (Module.finrank ℝ E : ℝ))]
  have hrad : ε ≤
      Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 * (1 / ε ^ 2) * b)) *
        (Real.exp ((Module.finrank ℝ E : ℝ) ^ 2) * ε) := by
    calc
      ε = Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2)) *
          (Real.exp ((Module.finrank ℝ E : ℝ) ^ 2) * ε) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hcoef))
        (mul_nonneg (Real.exp_pos _).le hε.le)
  intro t ht x hx
  simp only [zero_add, mul_one] at ht hx ⊢
  have hh := moving_ball_subset_initial_ball_of_curvature_bound S hS
    (by positivity : 0 ≤ 1 / ε ^ 2) p
    (by intro s hs; exact hs) (by intro s hs; exact hs) hcap ht
  simp only [sub_zero] at hh
  exact hcap t ht x (hh (riemannianBallOf_mono _ _ hrad hx))

end RicciFlow.Pseudolocality
