/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundNormalNorm
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundRicciJet
import RicciFlow.VolumeDichotomy.SignedNormalDrift

/-! # The true second potential-normal jet from curvature and the soliton equation

The normalization is the one in *Ricci Solitons in Dimensions 4 and Higher*,
MSM293, `tex/Chapter-01.tex`, equation `I-Ricci Soliton Equation Unified`:
Ric + Hess f = g/2. Metric compatibility differentiates this as an equality
of the genuine covariant tensor jets, not coordinate derivatives.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
private theorem normal_bound_unit_hess_estimate [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : gradientRicciSoliton g f 1) (hdim : Module.finrank ℝ E = 4) (x : M)
    (v w : TangentSpace I x) (hv : g.inner x v v = 1) (hw : g.inner x w w = 1)
    {K : ℝ} (hK : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K) :
    |hessFun g f x v w| ≤ 1/2+4*K := by
  have h := hn x v w
  have hi := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x v w
  rw [hv,hw,Real.sqrt_one,one_mul] at hi
  have hr := ricciTensor_abs_le_dim_mul_rmNorm_of_unit g x v w hv hw
  rw [hdim] at hr
  norm_num at hr
  change |ricciTensor g x v w| ≤ 4 * Real.sqrt (normSq0S g x 4 (metricRm04 g x)) at hr
  have he : hessFun g f x v w = (1/2:ℝ)*g.inner x v w - ricciTensor g x v w := by linarith
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith


/-- The actual normal's second covariant covector jet has a uniform bound
from Rm, ∇Rm, and its already controlled first jet. The smooth representative
is arbitrary subject to agreement with the potential normal on a neighborhood. -/
theorem potential_unit_normal_second_covector_norm_le
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (x : M) (hf : 11 ≤ f x) (hS : metricScalarAt g x ≤ 5)
    (ν : SmoothTangentField (I := I) (M := M))
    (hν : (fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f)
    {K₀ K₁ A : ℝ} (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hA : 0 ≤ A)
    (hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K₀)
    (hRm₁ : curvDerivNorm 1 g x ≤ K₁)
    (hfirst : ∀ V : TangentSpace I x, g.inner x V V = 1 →
      tangentMetricNorm g x (metricCov g (potentialUnitNormal g f) x V) ≤ A) :
    Real.sqrt (normSq0S g x 3 (metricNabla0S g (metricNabla0S g
      (partialEval0SField (metricTensorField g) ν)) x)) ≤
        8*(32*K₁+2*(1/2+4*K₀)*A+A^2) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hnorm := hn.2.2 x
  have hp : 0 < normGradSqFun g f x := by linarith
  let G : SmoothTangentField (I := I) (M := M) :=
    ⟨gradFun g f,gradFun_contMDiff_total g f.contMDiff⟩
  let r : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y => g.inner y (G y) (ν y),Metric.contMDiff_metric_inner g G ν⟩
  have hpos : ∀ᶠ y in 𝓝 x, 0 < normGradSqFun g f y :=
    (normGradSqFun_continuous g f.contMDiff).continuousAt.eventually (isOpen_Ioi.mem_nhds hp)
  have hu : (fun y => g.inner y (ν y) (ν y)) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hν,hpos] with y hy h
    rw [hy]; exact potentialUnitNormal_unit g f y h
  have hG : (fun y => G y) =ᶠ[𝓝 x] fun y => Real.sqrt (normGradSqFun g f y) • ν y := by
    filter_upwards [hν,hpos] with y hy h
    rw [hy,potentialUnitNormal,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne',one_smul]
    rfl
  have hr : (r : M → ℝ) =ᶠ[𝓝 x] fun y => Real.sqrt (normGradSqFun g f y) := by
    filter_upwards [hG,hu] with y hy h
    change g.inner y (G y) (ν y) = _
    rw [hy,map_smul,smul_apply,smul_eq_mul,h,mul_one]
  have he : (fun y => G y) =ᶠ[𝓝 x] fun y => r y • ν y := by
    filter_upwards [hr,hG] with y hy h
    rwa [hy]
  have hGx : G x = r x • ν x := he.self_of_nhds
  have hdν : metricCov g (fun y => ν y) x = metricCov g (potentialUnitNormal g f) x :=
    (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq ν.mdifferentiableAt
      ((potentialUnitNormal_contMDiffAt g f.contMDiff x hp).mdifferentiableAt (by simp))
      univ_mem hν
  have hdr (V : TangentSpace I x) (hV : g.inner x V V = 1) :
      |mvfderiv I r x V| ≤ (1/2:ℝ)+4*K₀ := by
    have hc := IsMetricCompatible.mvfderiv_inner (leviCivitaConnectionOfMetric_isMetricCompatible g)
      V G.mdifferentiableAt ν.mdifferentiableAt
    change mvfderiv I r x V =
      g.inner x (metricCov g (fun y => G y) x V) (ν x) +
      g.inner x (G x) (metricCov g (fun y => ν y) x V) at hc
    rw [hGx,map_smul,smul_apply,smul_eq_mul,g.symm x (ν x),
      orthogonal_unit_derivative g ν hu,mul_zero,add_zero] at hc
    rw [hc]
    rw [show g.inner x (metricCov g (fun y => G y) x V) (ν x) =
      hessFun g f x V (ν x) from (hessFun_eq_cov_grad g f.contMDiff x _ _).symm]
    exact normal_bound_unit_hess_estimate hn.2.1 hdim x _ _ hV hu.self_of_nhds hRm
  apply normalized_unit_covector_second_norm_bound g hdim r
    (partialEval0SField (metricTensorField g) G) ν x hu
  · filter_upwards [he] with y hy
    intro V
    rw [lowered_field_covector_apply,lowered_field_covector_apply,hy,
      map_smul,smul_apply,smul_eq_mul]
  · rw [hr.self_of_nhds]
    exact Real.one_le_sqrt.mpr (by linarith)
  · positivity
  · positivity
  · exact hA
  · exact (soliton_gradient_covector_second_norm_le g f hdim hn.2.1 x).trans
      (mul_le_mul_of_nonneg_left hRm₁ (by norm_num))
  · exact hdr
  · intro V hV
    rw [hdν]
    exact hfirst V hV

end RicciFlow.VolumeDichotomy
