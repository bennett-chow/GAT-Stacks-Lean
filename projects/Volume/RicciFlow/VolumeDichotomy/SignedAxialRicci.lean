/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBandRadialBounds
import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionSynchronous

/-! # Axial Ricci and potential-normal errors in signed-ray -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- The axial Ricci curvature is exactly the lower horizontal trace plus
one normal sectional curvature, in the actual principal four-frame. -/
theorem axial_ricci_eq_lower_trace_add_normal_section
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (μ : Fin 3 → ℝ)
    (hdiag : pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ) :
    ricciTensor g x (b 1) (b 1) = μ 1 + μ 2 + metricRm04 g x ![b 0,b 1,b 1,b 0] := by
  have ht := horizontal_hodge_trace_eq_half_scalar_sub_radial_ricci g x b hON
  have hd := pointwiseHorizontalHodgeMatrix_eq_horizontalRicci g x b hON 0 0
  rw [hdiag] at ht hd
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ite_true,
    Fin.sum_univ_three, mul_one] at ht hd
  change μ 0 = metricScalarAt g x / 2 - ricciTensor g x (b 0) (b 0) -
    ricciTensor g x (b 1) (b 1) + metricRm04 g x ![b 0,b 1,b 1,b 0] at hd
  linarith

omit [SigmaCompactSpace M] in
/-- The normal curvature bound transfers with no constant loss to the axial
Ricci versus lower trace error. -/
theorem axial_ricci_lower_trace_error
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (μ : Fin 3 → ℝ)
    (hdiag : pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ) :
    |ricciTensor g x (b 1) (b 1) - (μ 1 + μ 2)| =
      |metricRm04 g x ![b 0,b 1,b 1,b 0]| := by
  rw [axial_ricci_eq_lower_trace_add_normal_section g x b hON μ hdiag]
  congr 1
  ring

omit [SigmaCompactSpace M] in
/-- Differentiating true local tangency to a potential level identifies the
potential pairing of the axial acceleration, with its exact sign. -/
theorem axial_acceleration_potential_pairing
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (n : SmoothTangentField (I := I) (M := M)) (x : M)
    (hh : (fun y => g.inner y (n y) (gradFun g f y)) =ᶠ[𝓝 x] fun _ => 0) :
    g.inner x (gradFun g f x) (projectedEvolutionFieldDerivative g n n x) =
      -hessFun g f x (n x) (n x) := by
  let F : SmoothTangentField (I := I) (M := M) :=
    ⟨gradFun g f, gradFun_contMDiff_total g f.contMDiff⟩
  have hc := IsMetricCompatible.mvfderiv_inner (leviCivitaConnectionOfMetric_isMetricCompatible g)
    (n x) n.mdifferentiableAt F.mdifferentiableAt
  change mvfderiv I (fun y => g.inner y (n y) (gradFun g f y)) x (n x) = _ at hc
  rw [mvfderiv_eventuallyEq_congr (n x) hh, mvfderiv_const] at hc
  have he := hessFun_eq_cov_grad g f.contMDiff x (n x) (n x)
  change 0 = g.inner x (projectedEvolutionFieldDerivative g n n x) (gradFun g f x) +
    g.inner x (n x) (metricCov g (gradFun g f) x (n x)) at hc
  change hessFun g f x (n x) (n x) =
    g.inner x (metricCov g (gradFun g f) x (n x)) (n x) at he
  rw [g.symm x (n x) (metricCov g (gradFun g f) x (n x)), ← he] at hc
  linarith only [hc, g.symm x (gradFun g f x) (projectedEvolutionFieldDerivative g n n x)]

/-- On a normalized shrinker the radial weighted-divergence error has the
exact bounded-scalar form Ric(n,n)−1/2 for a locally horizontal unit field. -/
theorem normalized_axial_acceleration_potential_pairing
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f)
    (n : SmoothTangentField (I := I) (M := M)) (x : M)
    (hunit : g.inner x (n x) (n x) = 1)
    (hh : (fun y => g.inner y (n y) (gradFun g f y)) =ᶠ[𝓝 x] fun _ => 0) :
    g.inner x (gradFun g f x) (projectedEvolutionFieldDerivative g n n x) =
      ricciTensor g x (n x) (n x) - 1/2 := by
  rw [axial_acceleration_potential_pairing g f n x hh]
  have h := hn.2.1 x (n x) (n x)
  rw [hunit] at h
  linarith

end RicciFlow.VolumeDichotomy
