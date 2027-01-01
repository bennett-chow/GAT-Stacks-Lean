import Continuation.SignatureSecondOrderGreen.Current
import Continuation.SignatureRawLaplacian.TotalHessian

/-! Covariant derivative of the genuine tensor Dirichlet current. -/
noncomputable section
open Bundle DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- Differentiating the original current gives the Hessian and first-derivative pairings. -/
theorem inner_covariant_tensorDirichletCurrent (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : Tensor0SField ∞ s (I := I) (M := M)) (x : M) (X Y : TangentSpace I x) :
    g.inner x ((LeviCivita g) (fun y => tensorDirichletCurrent g A B y) x X) Y =
      inner0S g x s (((LeviCivita g).multilinear s).hessian (LeviCivita g)
        (fun y => A y) x X Y) (B x) +
      inner0S g x s ((LeviCivita g).multilinear s (fun y => A y) x Y)
        ((LeviCivita g).multilinear s (fun y => B y) x X) := by
  let D := metricNabla0S g A
  have heD : (fun y => Bundle.continuousMultilinearMap.curryLeftEquiv
      (𝕜 := ℝ) (F := E) (E := TangentSpace I) s y (D y)) =
      (fun y => (LeviCivita g).multilinear s (fun z => A z) y) := by
    funext y
    ext v tail
    exact totalNabla0SFun_apply_eq_multilinear s (LeviCivita g) A y v tail
  have hD : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E)) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E) y
        ((LeviCivita g).multilinear s (fun z => A z) y)) := by
    change ContMDiff I _ ∞ (fun y => TotalSpace.mk' _ y
      ((fun z => (LeviCivita g).multilinear s (fun w => A w) z) y))
    rw [← heD]
    exact D.contMDiff.multilinear_bundle_curry_left
  obtain ⟨V, hV, hcov⟩ := TensorLieDeriv.exists_cov_zero_at (LeviCivita g) x Y
  let C : Tensor0SField ∞ s (I := I) (M := M) :=
    { toFun y := (LeviCivita g).multilinear s (fun z => A z) y (V y)
      contMDiff_toFun := hD.clm_bundle_apply V.contMDiff }
  have he : (fun y => g.inner y (tensorDirichletCurrent g A B y) (V y)) =
      (fun y => inner0S g y s (C y) (B y)) :=
    funext fun y => inner_tensorDirichletCurrent g A B y (V y)
  have hm := leviCivitaConnectionOfMetric_isMetricCompatible g
    (tensorDirichletCurrent g A B).mdifferentiableAt V.mdifferentiableAt
    (by simp) X
  change mvfderiv I (fun y => g.inner y (tensorDirichletCurrent g A B y) (V y)) x X =
    g.inner x ((LeviCivita g) (fun y => tensorDirichletCurrent g A B y) x X) (V x) +
      g.inner x (tensorDirichletCurrent g A B x) ((LeviCivita g) (fun y => V y) x X) at hm
  rw [he, hcov] at hm
  simp only [zero_apply, map_zero, add_zero] at hm
  have hh := CovariantDerivative.hessian_apply ((LeviCivita g).multilinear s)
    (LeviCivita g) (hD.mdifferentiableAt (by simp)) V.mdifferentiableAt X
  rw [hcov] at hh
  simp only [zero_apply, map_zero, sub_zero] at hh
  rw [← hV]
  rw [← hm, mvfderiv_inner0S (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) s C B x X]
  rw [hh]
  rfl

end DifferentialGeometry.Tensor0SBundle
