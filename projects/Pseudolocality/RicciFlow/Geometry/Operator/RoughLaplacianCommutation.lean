/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CurvatureHeatCommutation
import RicciFlow.Geometry.Operator.RoughLaplacianDerivative

/-! # Rough Laplacian commutation for actual canonical tensor fields -/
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
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The spatial rough-Laplacian commutator for an actual smooth tensor.
Every Ricci and curvature derivative identity is supplied by the metric. -/
theorem roughLap_metricNabla_commutator
    {D : RealTimeInterval} {n q : ℕ} (S : SolutionOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D) (x : M)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, (S.base.metric (t : ℝ)).inner x (basis i) (basis j) =
      if i = j then (1 : ℝ) else 0)
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) q)
    (a : Fin n) (slots : Fin q → Fin n) :
    let g := S.base.metric (t : ℝ)
    let R := fun i j k l => S.base.rm04 (t : ℝ) x
      (vec4 (basis i) (basis j) (basis k) (basis l))
    let Ric := fun i j => metricRicci g x (vec2 (basis i) (basis j))
    let DRic := fun i j k => metricNablaRic g x (vec3 (basis i) (basis j) (basis k))
    let A0 := fun b : Fin q → Fin n => A x (fun r => basis (b r))
    let A1 := fun e (b : Fin q → Fin n) => metricNabla0S g A x
      (Fin.cons (basis e) (fun r => basis (b r)))
    roughLap0SField g (metricNabla0S g A) x
        (Fin.cons (basis a) (fun r => basis (slots r))) -
      metricNabla0S g (roughLap0SField g A) x
        (Fin.cons (basis a) (fun r => basis (slots r))) =
      (∑ e : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        R e a d c * covariantTensorSkewAction (A1 e) c d slots) +
      (∑ d : Fin n, Ric a d * A1 d slots) +
      ∑ c : Fin n, ∑ d : Fin n,
        DRic c a d * covariantTensorSkewAction A0 c d slots := by
  classical
  dsimp only
  rw [roughLap0SField_apply_orthonormal _ _ x basis horth,
    metricNabla0S_roughLap_apply_orthonormal _ _ x basis horth]
  have hOutput : Rm04OutputSkewAt (I := I) (S.base.rm04 (t : ℝ) x) :=
    rm04OutputSkew_regular S S.base.rm13 S.base.rm04
      (fun tau => rm13OfSolution S (tau : ℝ))
      (fun tau y => solution_rm04LowersRm13At S (tau : ℝ) y) t x
  exact uhlenbeck_roughLaplacian_covariantDerivative_commutator
    (fun i j k l => S.base.rm04 (t : ℝ) x
      (vec4 (basis i) (basis j) (basis k) (basis l)))
    (fun e i j k l => nablaRm04Field S (t : ℝ) x
      (vec5 (basis e) (basis i) (basis j) (basis k) (basis l)))
    (fun i j => metricRicci (S.base.metric (t : ℝ)) x (vec2 (basis i) (basis j)))
    (fun i j k => metricNablaRic (S.base.metric (t : ℝ)) x
      (vec3 (basis i) (basis j) (basis k)))
    (fun b => A x (fun r => basis (b r)))
    (fun e b => metricNabla0S (S.base.metric (t : ℝ)) A x
      (Fin.cons (basis e) (fun r => basis (b r))))
    (fun e f d b => metricNabla0S (S.base.metric (t : ℝ))
      (metricNabla0S (S.base.metric (t : ℝ))
        (metricNabla0S (S.base.metric (t : ℝ)) A)) x
      (Fin.cons (basis e) (Fin.cons (basis f)
        (Fin.cons (basis d) (fun r => basis (b r))))))
    (metricNabla0S_differentiated_components S t x basis horth A)
    (metricNabla0S_gradient_components S t x basis horth A)
    (actual_contracted_curvature_derivative_components S (t : ℝ) x basis horth)
    (fun e a c d => hOutput (basis e) (basis a) (basis c) (basis d))
    (actual_curvature_ricci_trace_components S t x basis horth) a slots

end RicciFlow.Geometry.Operator
