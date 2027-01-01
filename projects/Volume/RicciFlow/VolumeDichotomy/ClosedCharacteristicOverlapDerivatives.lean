/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Negative gradients on time-independent isometric chart overlaps -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Operator Filter Function
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- A local change of coordinates transports the negative gradient whenever the two
metrics agree at this point and the two potentials agree as germs. -/
theorem closedChart_negative_gradient_of_isometric_germ
    {d n : ℕ} {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) U] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]
    [IsManifold (𝓡 d) ∞ U] [IsManifold (𝓡 n) ∞ V]
    (g : SmoothRiemannianMetric (𝓡 d) U) (h : SmoothRiemannianMetric (𝓡 n) V)
    (e : U → V) (u : U → ℝ) (v : V → ℝ) (x : U)
    (localMap : IsLocalDiffeomorphAt (𝓡 d) (𝓡 n) ∞ e x)
    (metric : ∀ a b : TangentSpace (𝓡 d) x, h.inner (e x)
      (mfderiv (𝓡 d) (𝓡 n) e x a) (mfderiv (𝓡 d) (𝓡 n) e x b) = g.inner x a b)
    (pot : u =ᶠ[𝓝 x] v ∘ e) (dv : MDifferentiableAt (𝓡 n) 𝓘(ℝ) v (e x)) :
    mfderiv (𝓡 d) (𝓡 n) e x (-gradientFun g u x) = -gradientFun h v (e x) := by
  rw [map_neg,neg_inj]
  apply DifferentialGeometry.Geometry.Curvature.SmoothRiemannianMetric.eq_of_inner_eq_gen h
  intro w
  obtain ⟨z,rfl⟩ : ∃ z, (mfderiv (𝓡 d) (𝓡 n) e x) z = w :=
    (localMap.mfderivToContinuousLinearEquiv (by simp)).surjective w
  rw [metric,inner_gradientFun,inner_gradientFun]
  change mfderiv (𝓡 d) 𝓘(ℝ) u x z = mfderiv (𝓡 n) 𝓘(ℝ) v (e x)
    (mfderiv (𝓡 d) (𝓡 n) e x z)
  rw [pot.mfderiv_eq,mfderiv_comp x dv (localMap.mdifferentiableAt (by simp))]
  rfl

end RicciFlow.VolumeDichotomy
