/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The exponential metric barrier in Hamilton's tensor maximum principle

On a time slab, a uniform lower bound for the time derivative of the metric and
a one-sided Lipschitz estimate for the reaction control the perturbation by
a time-dependent multiple of the metric. A large exponential rate makes the
perturbed tensor a strict supersolution in every nonzero tangent direction.
-/

set_option autoImplicit false

noncomputable section

open Bundle Set DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Add a time-dependent scalar multiple of the current metric to a two-tensor. -/
def metricShift (G : ℝ → SmoothRiemannianMetric I M)
    (S : TwoTensorFamily (I := I) (M := M)) (b : ℝ → ℝ) :
    TwoTensorFamily (I := I) (M := M) :=
  fun t x v w => S t x v w + b t * (G t).inner x v w

/-- The shift of a smooth spatial section. At each time, the constant coefficient
is applied to the metric tensor field on that slice. -/
def metricShiftSection (G : ℝ → SmoothRiemannianMetric I M)
    (S : TwoTensorSecFamily (I := I) (M := M)) (b : ℝ → ℝ) :
    TwoTensorSecFamily (I := I) (M := M) :=
  fun t =>
    letI := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
    S t + b t • metricTensorField (I := I) (G t)

/-- Evaluation of the shifted section gives the ordinary sum on tangent vectors. -/
theorem metricShiftSection_apply (G : ℝ → SmoothRiemannianMetric I M)
    (S : TwoTensorSecFamily (I := I) (M := M)) (b : ℝ → ℝ) (t : ℝ)
    (x : M) (v w : TangentSpace I x) :
    twoTensorSecToFamily (metricShiftSection G S b) t x v w =
      metricShift G (twoTensorSecToFamily S) b t x v w := by
  simpa [metricShiftSection, metricShift, tensorBarrierSecFamily, tensorBarrierFamily]
    using tensorBarrierSec_apply G S (b t) 1 t t x v w

/-- The shift has the original first and second spatial derivatives throughout
the slab. The metric connection differentiates the current metric to zero. -/
theorem metricShift_spatial_derivatives [T2Space M]
    (cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (G : ℝ → SmoothRiemannianMetric I M)
    (S : TwoTensorSecFamily (I := I) (M := M)) (b : ℝ → ℝ)
    (nablaS : TensorNabla1SecFamily (I := I) (M := M))
    (nabla2S : TensorNabla2SecFamily (I := I) (M := M))
    (hmc : ∀ t, DifferentialGeometry.Geometry.Connection.IsMetricCompatible
      (I := I) (cov t) (G t))
    (hS : TensorSpatialDerivs (I := I) cov S nablaS nabla2S) :
    TensorSpatialDerivs (I := I) cov (metricShiftSection G S b) nablaS nabla2S := by
  refine ⟨fun t => ?_, hS.second⟩
  simpa [metricShiftSection, tensorBarrierSecFamily] using
    (barrierDerivs cov G S nablaS nabla2S (b t) 1 t hmc hS).first t
-- End of metricShift_spatial_derivatives

/-- With a lower metric-speed bound and a Lipschitz bound for scalar metric
shifts of size at most one, the exponential barrier is a strict supersolution.
The hypotheses measure the metric and the reaction on actual tangent vectors.
The preceding spatial derivative theorem identifies the displayed heat terms
with those of the shifted smooth section. -/
theorem exponential_metric_barrier_strict
    (G : ℝ → SmoothRiemannianMetric I M) (S : TwoTensorFamily (I := I) (M := M))
    (X : TimeDependentVectorField (I := I) (M := M)) (N : TwoTensorReaction (I := I) (M := M))
    (nabla2S : TensorNabla2Family (I := I) (M := M)) (nablaS : TensorNabla1Family (I := I) (M := M))
    {T K L A η : ℝ} (hA : K + L < A) (hη : 0 < η)
    (hsize : ∀ t ∈ Ioc 0 T, η * Real.exp (A * t) ≤ 1)
    (dm : TensorQuadraticFormFamily (I := I) (M := M))
    (hmetric : ∀ t ∈ Ioc 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (G s).inner x v v) (dm t x v) (Icc 0 T) t ∧
        -(K * (G t).inner x v v) ≤ dm t x v)
    (hreaction : ∀ t ∈ Ioc 0 T, ∀ a ∈ Icc (0 : ℝ) 1, ∀ x (v : TangentSpace I x),
      N t (G t) (fun y u w => S t y u w + a * (G t).inner y u w) x v v ≤
        N t (G t) (S t) x v v + L * a * (G t).inner x v v)
    (hPDE : TensorParabolicSupersolutionWithDriftOn G S X N nabla2S nablaS T) :
    TensorParabolicStrictInequalityWithDriftOn G
      (metricShift G S (fun t => η * Real.exp (A * t))) X N nabla2S nablaS (Ioc 0 T) := by
  obtain ⟨dS, htime, hsup⟩ := hPDE
  let b (t : ℝ) := η * Real.exp (A * t)
  have hbpos (t : ℝ) : 0 < b t := mul_pos hη (Real.exp_pos _)
  refine ⟨fun t x v => dS t x v + A * b t * (G t).inner x v v + b t * dm t x v, ?_, ?_⟩
  · intro t ht x v
    have hb : HasDerivAt b (A * b t) t := by
      have hd := (((hasDerivAt_id t).const_mul A).exp.const_mul η)
      change HasDerivAt b (η * (Real.exp (A * t) * (A * 1))) t at hd
      have he : η * (Real.exp (A * t) * (A * 1)) = A * b t := by
        dsimp [b]
        ring
      rwa [he] at hd
    have h := (htime t ht x v).add (hb.hasDerivWithinAt.mul (hmetric t ht x v).1)
    change HasDerivWithinAt ((fun s => S s x v v) + b * (fun s => (G s).inner x v v))
      (dS t x v + A * b t * (G t).inner x v v + b t * dm t x v) (Ioc 0 T) t
    simpa only [add_assoc] using h.mono (Ioc_subset_Icc_self : Ioc 0 T ⊆ Icc 0 T)
  · intro t ht x v hv
    have hm := mul_le_mul_of_nonneg_left (hmetric t ht x v).2 (hbpos t).le
    have hr := hreaction t ht (b t) ⟨(hbpos t).le, hsize t ht⟩ x v
    have hgain := mul_lt_mul_of_pos_right hA (mul_pos (hbpos t) ((G t).pos x v hv))
    have hs := hsup t ht x v
    change _ + N t (G t) (fun y u w => S t y u w + b t * (G t).inner y u w) x v v < _
    linarith only [hs, hr, hm, hgain]
-- End of exponential_metric_barrier_strict

end RicciFlow.Analysis.Parabolic
