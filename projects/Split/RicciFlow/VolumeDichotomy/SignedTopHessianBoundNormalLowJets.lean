/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopProjectionBoundNorm
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundMetric

/-! # Physical low normal-covector jets for the tensor contraction calculus -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] [T2Space M] in
/-- A coarse bound for the actual unit normal covector, independent of frames. -/
theorem unit_normal_covector_norm_le_two
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (hunit : g.inner x (ν x) (ν x) = 1) :
    Real.sqrt (normSq0S g x 1 (partialEval0SField (metricTensorField g) ν x)) ≤ 2 := by
  obtain ⟨b,_,ho⟩ := exists_metric_basis_with_first (sectionalPointMetricData g x) hdim (ν x) hunit
  change ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 at ho
  have hu i : g.inner x (b i) (b i) = 1 := by simpa using ho i i
  have hi := metricInverseInBasis_of_orthonormal g b ho
  have hc := sqrt_normSq0S_le_card_of_component_bound g x 1 b hi
    (partialEval0SField (metricTensorField g) ν x) 1 (by norm_num) (fun slots => by
      have hs : (fun a : Fin 1 => b (slots a)) = ![b (slots 0)] := by
        funext a; fin_cases a; rfl
      change |partialEval0SField (metricTensorField g) ν x (fun a => b (slots a))| ≤ _
      rw [hs,lowered_field_covector_apply]
      simpa only [hunit,hu,Real.sqrt_one,one_mul] using
        SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x (ν x) (b (slots 0)))
  norm_num only [Fintype.card_fun,Fintype.card_fin,Nat.cast_ofNat] at hc
  exact hc

/-- The true first normal-covector tensor is controlled by directional
covariant derivatives of the actual unit normal. -/
theorem unit_normal_covector_first_norm_le
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (hunit : g.inner x (ν x) (ν x) = 1) {A : ℝ} (hA : 0 ≤ A)
    (hν : ∀ V : TangentSpace I x, g.inner x V V = 1 →
      tangentMetricNorm g x (metricCov g (fun y => ν y) x V) ≤ A) :
    Real.sqrt (normSq0S g x 2 (metricNabla0S g
      (partialEval0SField (metricTensorField g) ν) x)) ≤ 4*A := by
  obtain ⟨b,_,ho⟩ := exists_metric_basis_with_first (sectionalPointMetricData g x) hdim (ν x) hunit
  change ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 at ho
  have hu i : g.inner x (b i) (b i) = 1 := by simpa using ho i i
  have hi := metricInverseInBasis_of_orthonormal g b ho
  have hc := sqrt_normSq0S_le_card_of_component_bound g x 2 b hi
    (metricNabla0S g (partialEval0SField (metricTensorField g) ν) x) A hA
      (fun slots => by
      have hs : (fun a : Fin 2 => b (slots a)) = ![b (slots 0),b (slots 1)] := by
        funext a; fin_cases a <;> rfl
      change |metricNabla0S g (partialEval0SField (metricTensorField g) ν) x
        (fun a => b (slots a))| ≤ _
      rw [hs,metricNabla_lowered_field_apply]
      have hh := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x
        (metricCov g (fun y => ν y) x (b (slots 0))) (b (slots 1))
      have hh' : |g.inner x (metricCov g (fun y => ν y) x (b (slots 0))) (b (slots 1))| ≤
          tangentMetricNorm g x (metricCov g (fun y => ν y) x (b (slots 0))) := by
        simpa only [hu,Real.sqrt_one,mul_one,tangentMetricNorm] using hh
      exact hh'.trans (hν _ (hu (slots 0))))
  norm_num only [Fintype.card_fun,Fintype.card_fin,Nat.cast_ofNat] at hc
  exact hc

end RicciFlow.VolumeDichotomy
