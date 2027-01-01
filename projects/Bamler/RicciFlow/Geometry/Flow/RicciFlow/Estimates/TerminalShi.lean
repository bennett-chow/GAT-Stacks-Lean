/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! # Terminal-ball and uniform positive-time Shi bounds for actual Ricci flows -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow

/-- The explicit pinned terminal-ball Shi coefficient, depending only on
dimension, derivative order, curvature bound, radius and slab length. -/
def terminalBallShiBound (n m : ℕ) (K R duration : ℝ) : ℝ :=
  shiLocalUniformBound n m (K * (duration / 4))
    ((R / (4 * Real.exp ((n : ℝ) ^ 2 * K * duration))) * Real.sqrt K /
      (4 * Real.exp ((n : ℝ) ^ 2 * K * (duration / 4)))) *
    K / Real.sqrt (duration / 4) ^ m

/-- The displayed coefficient is nonnegative for a nonnegative curvature
bound, including zero and totalized endpoint cases. -/
theorem terminalBallShiBound_nonneg (n m : ℕ) {K : ℝ} (hK : 0 ≤ K) (R duration : ℝ) :
    0 ≤ terminalBallShiBound n m K R duration := by
  exact div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hK)
    (pow_nonneg (Real.sqrt_nonneg _) _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Actual curvature-norm control on a fixed compact terminal ball gives
all spatial curvature derivative bounds on its terminal quarter ball and
the latter half of the slab, including the terminal time. -/
theorem IsRicciFlowOn.curvature_derivatives_on_terminal_ball
    {g : ℝ → SmoothRiemannianMetric I M} {a b K R : ℝ}
    (hg : IsRicciFlowOn g (Icc a b)) (hab : a < b) (hK : 0 < K) (hR : 0 < R)
    (p : M) (hcompact : IsCompact (riemannianClosedBallOf (g b) p R))
    (hcurv : ∀ t ∈ Icc a b, ∀ y ∈ riemannianClosedBallOf (g b) p R,
      Real.sqrt (Tensor0SBundle.normSq0S (g t) y 4 (metricRm04At (g t) y)) ≤ K) :
    ∀ m : ℕ, ∀ t ∈ Icc ((a + b) / 2) b,
      ∀ x ∈ riemannianClosedBallOf (g b) p (R / 4),
      curvDerivNorm m (g t) x ≤ terminalBallShiBound (Module.finrank ℝ E) m K R (b - a) := by
  let D := RealTimeInterval.closed a b hab.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hS : IsSolutionOn S := hg.isSolutionOn (uniqueDiffOn_Icc hab)
  apply shi_curvDerivNorm_on_terminal_ball S hS hab hK hR
    (fun _ h => h) (fun _ h => h) p hcompact
  intro t ht y hy
  exact (Real.sqrt_le_iff.mp (hcurv t ht y hy)).2

/-- A single explicit constant controls each curvature derivative at every
point and every time in [sigma,T]. A fixed radius-one terminal ball and
slab length sigma/2 make the constant independent of the point and time. -/
theorem IsRicciFlowOn.global_curvature_derivatives_on_positive_time
    [NeZero (Module.finrank ℝ E)]
    {g : ℝ → SmoothRiemannianMetric I M} {T K sigma : ℝ}
    (hg : IsRicciFlowOn g (Icc 0 T)) (hK : 0 < K) (hsigma : 0 < sigma)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (g t))
    (hcurv : ∀ t ∈ Icc 0 T, ∀ y : M,
      Real.sqrt (Tensor0SBundle.normSq0S (g t) y 4 (metricRm04At (g t) y)) ≤ K) :
    ∀ m : ℕ, ∀ t ∈ Icc sigma T, ∀ x : M,
      curvDerivNorm m (g t) x ≤
        terminalBallShiBound (Module.finrank ℝ E) m K 1 (sigma / 2) := by
  intro m t ht x
  have ht0 : 0 < t := hsigma.trans_le ht.1
  have hsub : Icc (t - sigma / 2) t ⊆ Icc 0 T := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hbound := (hg.mono hsub).curvature_derivatives_on_terminal_ball
    (by linarith : t - sigma / 2 < t) hK (by norm_num : (0 : ℝ) < 1) x
    ((hcomplete t ⟨ht0.le, ht.2⟩).closedEBall_isCompact x 1)
    (fun s hs y _ => hcurv s (hsub hs) y) m t
    (by constructor <;> linarith) x (by
      change riemannianEDistOf (g t) x x ≤ ENNReal.ofReal (1 / 4)
      rw [riemannianEDistOf_self]
      exact zero_le)
  simpa only [show t - (t - sigma / 2) = sigma / 2 by ring] using hbound

end RicciFlow.Geometry.Flow
