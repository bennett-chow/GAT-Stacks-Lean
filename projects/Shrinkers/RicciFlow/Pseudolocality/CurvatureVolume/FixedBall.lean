/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.Solution
import RicciFlow.Geometry.Flow.RicciFlow.ForwardMovingBall

/-! # The actual moving-ball to initial-ball receiving adapter -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace RicciFlow.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}

/-- The supplied moving-ball estimate controls the fixed initial ball with
an explicit spatial buffer. Both time faces and arbitrary initial time remain. -/
theorem fixed_ball_bound_of_curvatureVolumeEstimate
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (p : M) {a T r ε R : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hTscale : T ≤ (ε * r) ^ 2)
    (hbuffer : R ≤ Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 *
      (1 / (ε * r) ^ 2) * T)) * (ε * r / 2))
    (hslab : Icc a (a + T) ⊆ D.carrier) (hreg : Ioo a (a + T) ⊆ D.regular)
    (hest : CurvatureVolumeEstimate S.base.metric p a T r ε) :
    ∀ t ∈ Icc a (a + T), ∀ x ∈ riemannianBallOf (S.base.metric a) p R,
      curvatureNorm (S.base.metric t) x ≤ 1 / (ε * r) ^ 2 := by
  have hcap : ∀ t ∈ Icc a (a + T),
      ∀ x ∈ riemannianBallOf (S.base.metric t) p (ε * r),
        Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric t) x 4 (S.base.rm04 t x)) ≤
          1 / (ε * r) ^ 2 := by
    intro t ht x hx
    exact hest t (by simpa only [min_eq_left hTscale] using ht) x hx
  have h := curvature_bound_on_initial_ball_of_moving_bound S hS (by positivity)
    (mul_pos hε hr) p hslab hreg hcap
  intro t ht x hx
  apply h t ht x
  change riemannianEDistOf (S.base.metric a) p x < _
  apply hx.trans_le
  apply ENNReal.ofReal_le_ofReal
  simpa only [add_sub_cancel_left] using hbuffer

end RicciFlow.Pseudolocality
