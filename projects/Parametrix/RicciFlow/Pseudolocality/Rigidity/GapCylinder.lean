/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.TerminalBallContainment
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Pseudolocality.Rigidity.GapTimeWindow
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! # The original moving gap ball lies in the selected terminal cylinder -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Pseudolocality.Rigidity

/-- The dimensionless backward-time budget yields a uniform exponential
radius margin once the selected spatial parameter is large enough. -/
theorem gap_ball_cylinder_radius_margin {n Q alpha A delta : ℝ}
    (hQ : 0 < Q) (hwindow : delta ≤ alpha / (2 * Q))
    (hA : 10 * Real.exp (2 * n ^ 2 * alpha) * Real.sqrt (alpha / 2) < A) :
    Real.exp (n ^ 2 * (4 * Q) * delta) * Real.sqrt delta < A / (10 * Real.sqrt Q) := by
  have hbudget : Q * delta ≤ alpha / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * Q)).mp hwindow
    nlinarith
  have hexp : n ^ 2 * (4 * Q) * delta ≤ 2 * n ^ 2 * alpha := by
    nlinarith [mul_nonneg (sq_nonneg n) (sub_nonneg.mpr hbudget)]
  have hsqrt : Real.sqrt Q * Real.sqrt delta ≤ Real.sqrt (alpha / 2) := by
    rw [← Real.sqrt_mul hQ.le]
    exact Real.sqrt_le_sqrt hbudget
  apply (lt_div_iff₀ (by positivity : 0 < 10 * Real.sqrt Q)).mpr
  calc
    _ = 10 * Real.exp (n ^ 2 * (4 * Q) * delta) *
        (Real.sqrt Q * Real.sqrt delta) := by ring
    _ ≤ 10 * Real.exp (2 * n ^ 2 * alpha) * Real.sqrt (alpha / 2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
      · exact hsqrt
      · positivity
      · positivity
    _ < A := hA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The full moving gap ball is captured by the actual selected terminal
curvature cylinder. Its spatial margin follows from the existing local
curvature bound, not from an assumed distance comparison. -/
theorem gap_ball_subset_selected_terminal_ball
    {g : ℝ → SmoothRiemannianMetric I M} {T Q alpha A s : ℝ}
    (hg : IsRicciFlowOn g (Icc 0 T)) (hcomplete : RiemannianMetricComplete (g T))
    (hQ : 0 < Q) (hs : s ∈ Icc (T - alpha / (2 * Q)) T) (hs0 : 0 < s)
    (hA : 10 * Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * alpha) *
      Real.sqrt (alpha / 2) < A) (p : M)
    (hcurv : ∀ t ∈ Icc (T - alpha / (2 * Q)) T,
      ∀ y ∈ riemannianClosedBallOf (g T) p (A / (10 * Real.sqrt Q)),
      Real.sqrt (Tensor0SBundle.normSq0S (g t) y 4 (metricRm04At (g t) y)) ≤ 4 * Q) :
    riemannianBallOf (g s) p (Real.sqrt (T - s)) ⊆
      riemannianClosedBallOf (g T) p (A / (10 * Real.sqrt Q)) := by
  have hT : 0 < T := hs0.trans_le hs.2
  let D := RealTimeInterval.closed 0 T hT.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hS : IsSolutionOn S := hg.isSolutionOn (uniqueDiffOn_Icc hT)
  apply ball_subset_terminal_closedBall_of_curvature_bound S hS hs.2
    (K := 4 * Q) (by positivity)
    (fun t ht => ⟨hs0.le.trans ht.1, ht.2⟩)
    (fun t ht => ⟨hs0.trans ht.1, ht.2⟩) p
    (hcomplete.closedEBall_isCompact p _)
  · intro t ht y hy
    have h := hcurv t ⟨hs.1.trans ht.1, ht.2⟩ y hy
    have hnonneg := Tensor0SBundle.normSq0S_nonneg (g t) y 4 (metricRm04At (g t) y)
    have hsqrt := Real.sq_sqrt hnonneg
    change Tensor0SBundle.normSq0S (g t) y 4 (metricRm04At (g t) y) ≤ (4 * Q) ^ 2
    nlinarith [Real.sqrt_nonneg (Tensor0SBundle.normSq0S (g t) y 4 (metricRm04At (g t) y))]
  · exact gap_ball_cylinder_radius_margin hQ
      (by linarith [hs.1]) hA

end RicciFlow.Pseudolocality.Rigidity
