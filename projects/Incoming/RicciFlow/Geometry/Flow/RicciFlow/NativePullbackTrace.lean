/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import RicciFlow.Geometry.Flow.RicciFlow.NativeCircleQuadratic

/-! # A real trace of squared pullback velocities -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Bundle Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- Contract in the source orthonormal basis. The target
tangent space uses the given Riemannian metric at x. -/
def nativePullbackTraceContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [TopologicalSpace W] [ChartedSpace V W] [IsManifold 𝓘(ℝ, V) ∞ W]
    (h : SmoothRiemannianMetric 𝓘(ℝ, V) W) (x : W)
    (Y : E →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) x) (d : E),
    h.inner x (Y d) (Y d) ≤ ‖d‖ ^ 2 * ∑ i, h.inner x (Y (b i)) (Y (b i))

open scoped RealInnerProductSpace

/-- Apply Cauchy first to the real coordinates, then to the actual
target metric. Cancel the metric length only when it is positive. -/
theorem native_pullback_trace : nativePullbackTraceContract := by
  intro E _ _ ι _ b V _ _ W _ _ _ h x Y d
  let H := h.inner x (Y d) (Y d)
  let T := fun i => h.inner x (Y (b i)) (Y (b i))
  let A := fun i => h.inner x (Y d) (Y (b i))
  have hn (v : TangentSpace 𝓘(ℝ, V) x) : 0 ≤ h.inner x v v := by
    rcases eq_or_ne v 0 with hv | hv
    · simp [hv]
    exact (h.pos x v hv).le
  have hsum : (∑ i, ⟪b i, d⟫ * A i) = H := by
    have e := congrArg (fun u => h.inner x (Y d) (Y u)) (b.sum_repr' d)
    simpa only [map_sum, map_smul, smul_eq_mul] using e
  have ht : (∑ i, A i ^ 2) ≤ H * ∑ i, T i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h.metric_inner_cauchy_schwarz_sq x (Y d) (Y (b i))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ⟪b i, d⟫) A
  rw [hsum, b.sum_sq_inner_right] at hcs
  change H ≤ ‖d‖ ^ 2 * ∑ i, T i
  rcases (hn (Y d)).eq_or_lt with hz | hp
  · unfold H
    rw [← hz]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => hn _)
  apply le_of_mul_le_mul_left _ (show 0 < H from hp)
  rw [← sq, mul_left_comm H]
  exact hcs.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))

end DifferentialGeometry.PDE.RicciFlow
end
