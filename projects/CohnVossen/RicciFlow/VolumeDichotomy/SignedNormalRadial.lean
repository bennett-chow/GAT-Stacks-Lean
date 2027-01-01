import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionOperator
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity

/-! # Radial part of the rough drift of a unit vector -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow

open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [I.Boundaryless] [T2Space M] in
theorem orthogonal_unit_derivative (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) {x : M}
    (hu : (fun y => g.inner y (ν y) (ν y)) =ᶠ[𝓝 x] fun _ => 1) (v : TangentSpace I x) :
    g.inner x (metricCov g (fun y => ν y) x v) (ν x) = 0 := by
  have hc := IsMetricCompatible.mvfderiv_inner (leviCivitaConnectionOfMetric_isMetricCompatible g)
    v (ν.contMDiff.mdifferentiableAt (by simp)) (ν.contMDiff.mdifferentiableAt (by simp))
  rw [mvfderiv_eventuallyEq_congr v hu,mvfderiv_const] at hc
  change 0 = g.inner x (metricCov g (fun y => ν y) x v) (ν x) +
    g.inner x (ν x) (metricCov g (fun y => ν y) x v) at hc
  linarith only [hc,g.symm x (ν x) (metricCov g (fun y => ν y) x v)]

/-- The normal component of the drift Laplacian is minus the squared derivative of a unit
field. The derivative of the ambient frame and the potential drift both cancel. -/
theorem normal_drift_radial_component (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (ν : SmoothTangentField (I := I) (M := M))
    (e : Fin 4 → SmoothTangentField (I := I) (M := M)) {x : M}
    (hu : (fun y => g.inner y (ν y) (ν y)) =ᶠ[𝓝 x] fun _ => 1) :
    g.inner x (normalDriftInFrame g f (fun y => ν y) e x) (ν x) =
      -∑ i, g.inner x (metricCov g (fun y => ν y) x (e i x))
        (metricCov g (fun y => ν y) x (e i x)) := by
  have hz := orthogonal_unit_derivative g ν hu
  have h₂ (i : Fin 4) :
      g.inner x (metricCov g (fun y => metricCov g (fun z => ν z) y (e i y)) x (e i x)) (ν x) =
        -g.inner x (metricCov g (fun y => ν y) x (e i x))
          (metricCov g (fun y => ν y) x (e i x)) := by
    let D := fun y => metricCov g (fun z => ν z) y (e i y)
    have hD : ContMDiff I (I.prod 𝓘(ℝ,E)) ∞ (T% D) :=
      covApply_contMDiff (cov := LeviCivita g) (e i).contMDiff ν.contMDiff
    have he : (fun y => g.inner y (D y) (ν y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hu.eventuallyEq_nhds] with y hy
      exact orthogonal_unit_derivative g ν hy (e i y)
    have hc := IsMetricCompatible.mvfderiv_inner (leviCivitaConnectionOfMetric_isMetricCompatible g)
      (e i x) (hD.mdifferentiableAt (by simp)) (ν.contMDiff.mdifferentiableAt (by simp))
    rw [mvfderiv_eventuallyEq_congr (e i x) he,mvfderiv_const] at hc
    change 0 = g.inner x (metricCov g D x (e i x)) (ν x) + g.inner x (D x) (D x) at hc
    exact eq_neg_of_add_eq_zero_left hc.symm
  unfold normalDriftInFrame
  simp only [map_sub,sub_apply,map_sum,sum_apply,hz,sub_zero,h₂,Finset.sum_neg_distrib]

end RicciFlow.VolumeDichotomy
