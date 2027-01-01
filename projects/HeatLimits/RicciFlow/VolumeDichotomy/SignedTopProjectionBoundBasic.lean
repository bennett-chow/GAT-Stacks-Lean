/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiBlocks
import RicciFlow.VolumeDichotomy.HorizontalProjectionJet

/-! # The physical covariant derivative of the lower-plane projector

The computation uses the metric connection and the Leibniz rule, as in GSM206,
`tex/Chapter-5-Hypersurfaces.tex`, the connection and tensor-derivative discussion
preceding the induced-connection formula `Induced Cov Deriv Embedded Hyp`.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem lower_plane_covariant_fields
    (g : SmoothRiemannianMetric I M) (ν n X U V : SmoothTangentField (I := I) (M := M))
    (x : M) :
    metricNabla0S g (bianchiLowerPlaneTensor g ν n) x ![X x,U x,V x] =
      -g.inner x (metricCov g (fun y => ν y) x (X x)) (U x) * g.inner x (ν x) (V x) -
      g.inner x (ν x) (U x) * g.inner x (metricCov g (fun y => ν y) x (X x)) (V x) -
      g.inner x (metricCov g (fun y => n y) x (X x)) (U x) * g.inner x (n x) (V x) -
      g.inner x (n x) (U x) * g.inner x (metricCov g (fun y => n y) x (X x)) (V x) := by
  have hs (A B : SmoothTangentField (I := I) (M := M)) :=
    (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g A B).mdifferentiableAt
      (by simp) (x := x)
  have hi (A B : SmoothTangentField (I := I) (M := M)) :
      mvfderiv I (fun y => g.inner y (A y) (B y)) x (X x) =
        g.inner x (metricCov g (fun y => A y) x (X x)) (B x) +
          g.inner x (A x) (metricCov g (fun y => B y) x (X x)) := by
    exact (LeviCivita_isMetricCompatible g).apply A.mdifferentiableAt B.mdifferentiableAt (X x)
  have hp (A : SmoothTangentField (I := I) (M := M)) :=
    DifferentialGeometry.Geometry.Operator.mvfderiv_mul (X x) (hs A U) (hs A V)
  have hsub := DifferentialGeometry.Tensor.RicciIdentity.mvfderiv_sub_at
    (f := fun y => g.inner y (U y) (V y) - g.inner y (ν y) (U y) * g.inner y (ν y) (V y))
    (g := fun y => g.inner y (n y) (U y) * g.inner y (n y) (V y)) (X x)
    ((hs U V).sub ((hs ν U).mul (hs ν V))) ((hs n U).mul (hs n V))
  have hsub' := DifferentialGeometry.Tensor.RicciIdentity.mvfderiv_sub_at
    (f := fun y => g.inner y (U y) (V y))
    (g := fun y => g.inner y (ν y) (U y) * g.inner y (ν y) (V y)) (X x)
    (hs U V) ((hs ν U).mul (hs ν V))
  rw [metricNabla_twoTensor_moving_frame]
  simp only [bianchiLowerPlaneTensor_apply]
  rw [hsub, hsub', hp ν, hp n, hi U V, hi ν U, hi ν V, hi n U, hi n V]
  ring

/-- No derivative of a moving frame occurs in this identity. Both fields are
physical ambient fields, and all four normal/top-line product terms remain. -/
theorem lower_plane_covariant_apply
    (g : SmoothRiemannianMetric I M) (ν n : SmoothTangentField (I := I) (M := M))
    (x : M) (D U V : TangentSpace I x) :
    metricNabla0S g (bianchiLowerPlaneTensor g ν n) x ![D,U,V] =
      -g.inner x (metricCov g (fun y => ν y) x D) U * g.inner x (ν x) V -
      g.inner x (ν x) U * g.inner x (metricCov g (fun y => ν y) x D) V -
      g.inner x (metricCov g (fun y => n y) x D) U * g.inner x (n x) V -
      g.inner x (n x) U * g.inner x (metricCov g (fun y => n y) x D) V := by
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x D
  obtain ⟨Y,hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x U
  obtain ⟨Z,hZ⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x V
  simpa only [hX,hY,hZ] using lower_plane_covariant_fields g ν n X Y Z x

end RicciFlow.VolumeDichotomy
