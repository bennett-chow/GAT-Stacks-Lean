import RicciFlow.CheegerNaber2015.FourManifold.RadialFlow.Cutoff
import DifferentialGeometry.Geometry.Metric.LieDerivative.Flow

/-! Lie derivative of the metric for the true half-gradient dilation field on its plateau. -/
noncomputable section
open Set Manifold TopologicalSpace Filter Bundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle PDE.DeTurck
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M]

/-- Where a smooth field equals half the gradient of a potential with Hessian twice the
metric, its Lie derivative on every pair of tangent vectors is exactly twice the metric. -/
theorem lieDerivMetric_eq_twice_of_radial_germ (g : SmoothRiemannianMetric (𝓡 4) M)
    {f : M → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f)
    (X : Cₛ^∞⟮𝓡 4; E, (TangentSpace (𝓡 4) : M → Type _)⟯) (x : M)
    (hX : ∀ᶠ z in 𝓝 x, X z = (1 / 2 : ℝ) • gradFun g f z)
    (hH : hessTensorAt g f x = (2 : ℝ) • metricTensor0S g x)
    (v w : TangentSpace (𝓡 4) x) :
    lieDerivMetric g X x v w = 2 * g.inner x v w := by
  let G := gradFun g f
  let cov := LeviCivita g
  have hs := gradFun_contMDiff_total g hf
  have hG : ∀ u, cov G x u = (2 : ℝ) • u := by
    intro u
    apply metricFlatLinear_injective g x
    ext a
    change g.inner x (cov G x u) a = g.inner x ((2 : ℝ) • u) a
    rw [← hessFun_eq_cov_grad g hf x u a]
    have hh := congrArg (fun T : Tensor0SSpace 2 (𝓡 4) x => T (vec2 (I := 𝓡 4) u a)) hH
    simpa only [hessTensorAt_apply,smul_eq_mul,metricTensor0S_apply,map_smul,smul_apply,
      show vec2 (I := 𝓡 4) u a 0 = u from rfl,show vec2 (I := 𝓡 4) u a 1 = a from rfl] using hh
  have hX' : cov (X : ∀ z, TangentSpace (𝓡 4) z) x = cov ((1 / 2 : ℝ) • G) x :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (X.contMDiff.mdifferentiable (by simp) x)
      ((hs.const_smul_section (a := (1 / 2 : ℝ))).mdifferentiable (by simp) x) univ_mem hX
  have hscale := cov.isCovariantDerivativeOnUniv.smul_const (1 / 2 : ℝ)
    (hs.mdifferentiable (by simp) x)
  have hId (u : TangentSpace (𝓡 4) x) : cov (X : ∀ z, TangentSpace (𝓡 4) z) x u = u := by
    rw [hX',hscale]
    change (1 / 2 : ℝ) • cov G x u = u
    rw [hG,smul_smul]
    norm_num
  rw [PDE.RicciFlow.Pullback.cartan_formula_for_lie_deriv_metric g X x v w,hId,hId]
  ring

end DifferentialGeometry.FourManifold
