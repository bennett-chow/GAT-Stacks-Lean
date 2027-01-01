/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovectorRoughCommutation
import RicciFlow.Geometry.Operator.DifferentialRoughDerivative
import RicciFlow.Geometry.Operator.HessianTensorCoordinates

/-! # Actual scalar Hessian rough-Laplacian identity -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The actual Hessian rough Laplacian with all Ricci derivative terms
explicit. No geometric commutator is assumed as an input. -/
theorem hessian_rough_laplacian_components
    {D : RealTimeInterval} {n : ℕ} (S : SolutionOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D) (x : M)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, (S.base.metric (t : ℝ)).inner x (basis i) (basis j) =
      if i = j then (1 : ℝ) else 0)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (a b : Fin n) :
    let g := S.base.metric (t : ℝ)
    let H := fun i j => hessFun g u x (basis i) (basis j)
    let R := fun i j k l => S.base.rm04 (t : ℝ) x
      (vec4 (basis i) (basis j) (basis k) (basis l))
    let Ric := fun i j => metricRicci g x (vec2 (basis i) (basis j))
    roughLap0SField g (metricNabla0S g (duSec u hu)) x (vec2 (basis a) (basis b)) =
      hessFun g (laplacian (metricCov g) g u) x (basis a) (basis b) +
      metricNablaRic g x (vec3 (basis a) (basis b) (gradientFun g u x)) +
      metricNablaRic g x (vec3 (basis b) (basis a) (gradientFun g u x)) -
      metricNablaRic g x (vec3 (gradientFun g u x) (basis a) (basis b)) +
      (∑ d : Fin n, Ric b d * H a d) + (∑ d : Fin n, Ric a d * H d b) +
      2 * ∑ e : Fin n, ∑ d : Fin n, R e a d b * H e d := by
  classical
  let g := S.base.metric (t : ℝ)
  dsimp only
  have hC := roughLap_metricNabla_covector_commutator S t x basis horth (duSec u hu) a b
  have hD := metricNabla_roughLap_differential_apply g u hu x (basis a) (basis b)
  let hL : ContMDiff I 𝓘(ℝ, ℝ) ∞ (laplacian (metricCov g) g u) :=
    contMDiff_laplacian_leviCivita g hu
  change metricNabla0S g (roughLap0SField g (duSec u hu)) x (vec2 (basis a) (basis b)) =
    metricNabla0S g (duSec (laplacian (metricCov g) g u) hL) x
      (vec2 (basis a) (basis b)) +
    metricNablaRic g x (vec3 (basis a) (basis b) (gradientFun g u x)) +
    metricRicci g x (vec2 (basis b) ((metricCov g (gradientFun g u) x) (basis a))) at hD
  dsimp only at hC
  simp only [metricNabla_differential_eq_hessFun, duSec_apply,
    differential1FormFun_apply_eq_mvfderiv] at hC hD
  have hlast (v w z : TangentSpace I x) :
      Function.update (vec3 v w 0) 2 z = vec3 v w z := by
    funext i
    fin_cases i <;> simp [vec3]
  have hfirst (v w z : TangentSpace I x) :
      Function.update (vec3 0 v w) 0 z = vec3 z v w := by
    funext i
    fin_cases i <;> simp [vec3]
  have hsecond (v z : TangentSpace I x) :
      Function.update (vec2 v 0) 1 z = vec2 v z := by
    funext i
    fin_cases i <;> simp [vec2]
  have hNRlast (v w : TangentSpace I x) :
      metricNablaRic g x (vec3 v w (gradientFun g u x)) =
        ∑ d : Fin n, metricNablaRic g x (vec3 v w (basis d)) *
          mvfderiv (I := I) u x (basis d) := by
    have h := tensor0S_apply_slot_orthonormal g x basis horth
      (metricNablaRic g x) (vec3 v w 0) 2 (gradientFun g u x)
    simpa only [hlast, inner_gradientFun, mul_comm] using h
  have hNRfirst :
      metricNablaRic g x (vec3 (gradientFun g u x) (basis a) (basis b)) =
        ∑ d : Fin n, metricNablaRic g x (vec3 (basis d) (basis a) (basis b)) *
          mvfderiv (I := I) u x (basis d) := by
    have h := tensor0S_apply_slot_orthonormal g x basis horth
      (metricNablaRic g x) (vec3 0 (basis a) (basis b)) 0 (gradientFun g u x)
    simpa only [hfirst, inner_gradientFun, mul_comm] using h
  have hRic : metricRicci g x
      (vec2 (basis b) ((metricCov g (gradientFun g u) x) (basis a))) =
      ∑ d : Fin n, metricRicci g x (vec2 (basis b) (basis d)) *
        hessFun g u x (basis a) (basis d) := by
    have h := tensor0S_apply_slot_orthonormal g x basis horth
      (metricRicci g x) (vec2 (basis b) 0) 1
      ((metricCov g (gradientFun g u) x) (basis a))
    simp only [hsecond] at h
    have hH (d : Fin n) : g.inner x
        ((metricCov g (gradientFun g u) x) (basis a)) (basis d) =
        hessFun g u x (basis a) (basis d) := (hessFun_eq_cov_grad g hu x _ _).symm
    simpa only [hH, mul_comm] using h
  rw [hRic] at hD
  rw [← hNRlast (basis b) (basis a), ← hNRfirst] at hC
  linarith [hC, hD]

end RicciFlow.Geometry.Operator
