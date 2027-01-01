/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualEquation
import RicciFlow.Geometry.Operator.Hessian.GradientPairing
import RicciFlow.Geometry.Operator.Gradient.SmoothPairing
import RicciFlow.Geometry.Operator.HeatBochner
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

/-! # The physical-time Bochner identity for a backward drift-heat test

The actual Ricci-flow metric derivative and the actual drift equation
give the positive Hessian term in physical time. Curvature and potential
Hessian contributions are retained, rather than set to soliton values.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Backward drift heat under actual Ricci flow has its exact physical-time
Bochner identity. The potential is an arbitrary smooth spatial scalar;
no exact soliton identity or curvature sign is assumed. -/
theorem closedTangent_backward_drift_gradient_bochner
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {c d t : ℝ} (htflow : t ∈ J.regular) (ht : t ∈ Ioo c d)
    (v : ℝ → M → ℝ) (f : M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Ioo c d ×ˢ univ))
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdual : ∀ y, HasDerivAt (fun r => v r y)
      (-sliceLaplacian S.base.metric t (v t) y +
        2 * (S.base.metric t).inner y (gradientFun (S.base.metric t) f y)
          (gradientFun (S.base.metric t) (v t) y)) t) (x : M) :
    let g := S.base.metric
    let q (r : ℝ) := normGradSqFun (g r) (v r)
    deriv (fun r => q r x) t+sliceLaplacian g t (q t) x-
      2*(g t).inner x (gradientFun (g t) f x) (gradientFun (g t) (q t) x) =
        2*normSq0S (g t) x 2 (hessTensorAt (g t) (v t) x)+
          4*metricRicciAt (g t) x (vec2 (gradientFun (g t) (v t) x)
            (gradientFun (g t) (v t) x))+
          4*hessFun (g t) f x (gradientFun (g t) (v t) x)
            (gradientFun (g t) (v t) x) := by
  intro g q
  have hvs : ContMDiff I 𝓘(ℝ) ∞ (v t) := hv.comp_contMDiff
    (f := fun y : M => (t,y)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨ht,mem_univ _⟩)
  let C (y : M) := (g t).inner y (gradientFun (g t) f y) (gradientFun (g t) (v t) y)
  let F (y : M) := -sliceLaplacian g t (v t) y+2*C y
  have htime : (fun y => deriv (fun r => v r y) t) = F := funext fun y => (hdual y).deriv
  have hdf (X : TangentSpace I x) : HasDerivAt
      (fun r => mvfderiv (I := I) (v r) x X) (mvfderiv (I := I) F x X) t := by
    simpa only [htime] using hasDerivAt_mvfderiv_time_of_contMDiffOn isOpen_Ioo ht
      (hv.of_le (by simp)) (BoundarylessManifold.isInteriorPoint (I := I)) X
  have hg (X Y : TangentSpace I x) : HasDerivAt (fun r => (g r).inner x X Y)
      (-2*metricRicciAt (g t) x (vec2 X Y)) t := metricDerivAt S hS ⟨t,htflow⟩ x X Y
  have hd := (normGradSq_time g v F (metricRicciAt (g t) x) hg hdf).deriv
  have hC : ContMDiff I 𝓘(ℝ) ∞ C := contMDiff_gradient_pairing (g t) hf hvs
  have hL : ContMDiff I 𝓘(ℝ) ∞ (sliceLaplacian g t (v t)) :=
    contMDiff_laplacian_leviCivita (g t) hvs
  have hgradF : gradientFun (g t) F x =
      -gradientFun (g t) (sliceLaplacian g t (v t)) x+(2:ℝ) • gradientFun (g t) C x := by
    have hscale : MDifferentiableAt I 𝓘(ℝ) (fun y => (2:ℝ)*C y) x :=
      mdifferentiableAt_const.mul (hC.mdifferentiableAt (by simp))
    change gradientFun (g t) (fun y => -sliceLaplacian g t (v t) y+2*C y) x = _
    have hneg : gradientFun (g t) (fun y => -sliceLaplacian g t (v t) y) x =
        -gradientFun (g t) (sliceLaplacian g t (v t)) x :=
      gradientFun_neg (g t) (hL.mdifferentiableAt (by simp))
    rw [gradientFun_add (g t) (hL.neg.mdifferentiableAt (by simp)) hscale,hneg]
    exact congrArg (fun V => -gradientFun (g t) (sliceLaplacian g t (v t)) x+V)
      (gradientFun_const_smul (g t) 2 (hC.mdifferentiableAt (by simp)))
  rw [hgradF] at hd
  simp only [map_add,add_apply,map_neg,neg_apply,map_smul,smul_apply,smul_eq_mul] at hd
  have hLap := laplacian_gradient_norm_sq_eq (g t) hvs x
  rw [hessianSec_eq_hessTensorAt] at hLap
  change sliceLaplacian g t (q t) x =
    2*normSq0S (g t) x 2 (hessTensorAt (g t) (v t) x)+
      2*metricRicciAt (g t) x (vec2 (gradientFun (g t) (v t) x)
        (gradientFun (g t) (v t) x))+
      2*(g t).inner x (gradientFun (g t) (v t) x)
        (gradientFun (g t) (sliceLaplacian g t (v t)) x) at hLap
  rw [(g t).symm x (gradientFun (g t) (v t) x)
    (gradientFun (g t) (sliceLaplacian g t (v t)) x)] at hLap
  have hpair := inner_gradient_pairing_eq_hess_apply_add (g t) hf hvs x
    (gradientFun (g t) (v t) x)
  have hnorm := inner_gradient_normGradSq_eq_two_hess_apply (g t) hvs x
    (gradientFun (g t) f x)
  rw [(g t).symm x (gradientFun (g t) (q t) x) (gradientFun (g t) f x),
    (hessFun_symm_of_boundaryless (g t) hvs) x] at hnorm
  change deriv (fun r => q r x) t =
    2*metricRicciAt (g t) x (vec2 (gradientFun (g t) (v t) x)
      (gradientFun (g t) (v t) x))+
      2*(-(g t).inner x (gradientFun (g t) (sliceLaplacian g t (v t)) x)
        (gradientFun (g t) (v t) x)+
          2*(g t).inner x (gradientFun (g t) C x) (gradientFun (g t) (v t) x)) at hd
  change sliceLaplacian g t (q t) x = _ at hLap
  change (g t).inner x (gradientFun (g t) C x) (gradientFun (g t) (v t) x) = _ at hpair
  linarith only [hd,hLap,hpair,hnorm]

end RicciFlow.VolumeDichotomy
