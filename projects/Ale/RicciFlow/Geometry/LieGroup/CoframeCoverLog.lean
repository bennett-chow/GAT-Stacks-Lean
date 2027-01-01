/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.CoframeCoverLift
import RicciFlow.Geometry.LieGroup.ExponentialPathLifting

/-! # Endpoint logarithms of short paths in a coframe quotient

Lift the actual base path through the given covering and then through the
genuine group exponential from the specified initial logarithm. The coframe
compatibility identifies the two actual speeds, with no injectivity assumption
on the exponential or selected-logarithm convention.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open DifferentialGeometry Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- A short actual path from p(exp x) has an endpoint logarithm in the
controlled ball, at distance at most twice its actual coframe-speed integral
from that same x. -/
theorem exists_log_endpoint_of_short_coframe_path
    (p : G → M) (hp : ContMDiff I J ∞ p) (hcover : IsCoveringMap p)
    (omega : ∀ q : M, TangentSpace J q ≃L[ℝ] E)
    (hcoframe : ∀ g : G,
      (omega (p g)).toContinuousLinearMap.comp (mfderiv I J p g) =
        (leftTranslateTangentEquiv (I := I) g).symm.toContinuousLinearMap)
    {r : ℝ} (hr : ‖tangentBracket (I := I) (G := G)‖ * r ≤ 1 / 4)
    (x : E) (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J 1 γ)
    (hstart : p (exp (I := I) (G := G) x) = γ 0)
    (hv : IntervalIntegrable
      (fun t => ‖omega (γ t) (mfderiv 𝓘(ℝ, ℝ) J γ t (1 : ℝ))‖) volume 0 1)
    (hlen : ‖x‖ + 2 * (∫ t in (0 : ℝ)..1,
      ‖omega (γ t) (mfderiv 𝓘(ℝ, ℝ) J γ t (1 : ℝ))‖) < r) :
    ∃ y : E, ‖y‖ < r ∧ p (exp (I := I) (G := G) y) = γ 1 ∧
      ‖y - x‖ ≤ 2 * (∫ t in (0 : ℝ)..1,
        ‖omega (γ t) (mfderiv 𝓘(ℝ, ℝ) J γ t (1 : ℝ))‖) := by
  obtain ⟨ζ, hζ, hζ₀, hpζ, hvel⟩ :=
    exists_C1_lift_preserving_coframe_velocity p hp hcover omega hcoframe γ hγ
      (exp (I := I) (G := G) x) hstart
  obtain ⟨η, hη, _, hdist⟩ := exists_exp_lift_of_integral_lt (I := I) (G := G)
    (γ := ζ) (x₀ := x)
    (show (0 : ℝ) ≤ 1 by norm_num) hr hζ.contMDiffOn hv
    (fun t _ => norm_nonneg _) (fun t _ => (congrArg norm (hvel t)).le) hζ₀.symm hlen
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, le_rfl⟩
  refine ⟨η 1, ?_, ?_, hdist 1 h1⟩
  · simpa only [Metric.mem_ball, dist_zero_right] using (hη.2.2 1 h1).1
  · exact (congrArg p (hη.2.2 1 h1).2).trans (hpζ 1)

end LieGroup
