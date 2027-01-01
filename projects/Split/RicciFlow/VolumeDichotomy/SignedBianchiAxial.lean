/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPlaneDivergenceZeroExtension
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric

/-! # The axial contracted differential identity for an actual tensor eigenfield

This is the first row of `VolumeDichotomy02.tex`, `eq:signed-bianchi`, before
estimating the actual divergence error. The spectral equation is differentiated;
the desired divergence contraction is not assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Differentiate the genuine eigen-covector relation. All moving-slot
connection terms remain explicit until metric compatibility cancels them. -/
theorem bianchi_eigenfield_covariant_derivative
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (n X U : SmoothTangentField (I := I) (M := M)) (w : C^∞⟮I, M; ℝ⟯) (x : M)
    (heigen : ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y,
      A y ![V,n y] = w y * g.inner y V (n y)) :
    metricNabla0S g A x ![X x,U x,n x] =
      mvfderiv I w x (X x) * g.inner x (U x) (n x) +
      w x * g.inner x (U x) (metricCov g (fun y => n y) x (X x)) -
      A x ![U x,metricCov g (fun y => n y) x (X x)] := by
  have hf : (fun y => A y ![U y,n y]) =ᶠ[𝓝 x]
      fun y => w y * g.inner y (U y) (n y) :=
    heigen.mono fun y hy => hy (U y)
  have hi := (LeviCivita_isMetricCompatible g).apply
    U.mdifferentiableAt n.mdifferentiableAt (X x)
  change mvfderiv I (fun y => g.inner y (U y) (n y)) x (X x) =
    g.inner x (metricCov g (fun y => U y) x (X x)) (n x) +
      g.inner x (U x) (metricCov g (fun y => n y) x (X x)) at hi
  have hp := DifferentialGeometry.Geometry.Operator.mvfderiv_mul (X x)
    (w.contMDiff.mdifferentiableAt (by simp))
    ((DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g U n).mdifferentiableAt
      (by simp))
  rw [metricNabla_twoTensor_moving_frame g A X U n x,
    mvfderiv_eventuallyEq_congr (X x) hf, hp, hi, heigen.self_of_nhds]
  ring

/-- Exact axial divergence identity in any actual orthonormal frame.
For unit n the contraction of E with ∇n equals that of its lower block. -/
theorem bianchi_eigenfield_axial_divergence
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (n : SmoothTangentField (I := I) (M := M)) (w : C^∞⟮I, M; ℝ⟯) (x : M)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (B : Fin (Module.finrank ℝ E) → SmoothTangentField (I := I) (M := M))
    (hB : ∀ i, B i x = b i)
    (ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (heigen : ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y,
      A y ![V,n y] = w y * g.inner y V (n y)) :
    covDiv0SField g A x ![n x] =
      mvfderiv I w x (n x) + w x * divergence (metricCov g) (fun y => n y) x -
        ∑ i, A x ![b i,metricCov g (fun y => n y) x (b i)] := by
  classical
  have hc (i) : b.coord i (n x) = g.inner x (b i) (n x) := by
    simpa using coord_eq_sum_inverseMetric_mul_inner g x b
      (fun i j => if i = j then 1 else 0) (metricInverseInBasis_of_orthonormal g b ho) i (n x)
  have hv : (∑ i, g.inner x (b i) (n x) • b i) = n x := by
    simp only [← hc]
    exact b.sum_repr (n x)
  have hd : (∑ i, mvfderiv I w x (b i) * g.inner x (b i) (n x)) =
      mvfderiv I w x (n x) := by
    calc
      _ = mvfderiv I w x (∑ i, g.inner x (b i) (n x) • b i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := congrArg (mvfderiv I w x) hv
  have hH := trace_eq_ortho_sum g x (metricCov g (fun y => n y) x).toLinearMap
    (fun i => b i) ho
  have hH' : (∑ i, g.inner x (b i) (metricCov g (fun y => n y) x (b i))) =
      divergence (metricCov g) (fun y => n y) x := by
    unfold divergence
    rw [hH]
    apply Finset.sum_congr rfl
    intro i _
    exact g.symm x _ _
  have hj (i) := bianchi_eigenfield_covariant_derivative g A n (B i) (B i) w x heigen
  simp only [hB] at hj
  rw [covDiv_twoTensor_eq_sum_orthonormal g A x b ho (n x)]
  simp_rw [hj]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hd]
  rw [hH']

end RicciFlow.VolumeDichotomy
