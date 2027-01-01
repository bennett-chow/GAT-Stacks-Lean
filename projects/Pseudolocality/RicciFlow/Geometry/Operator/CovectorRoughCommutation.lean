/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.RoughLaplacianCommutation

/-! # Explicit actual covector rough-Laplacian commutation -/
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

/-- The actual covector commutator, with both curvature-derivative terms
explicit for cancellation against the heat connection variation. -/
theorem roughLap_metricNabla_covector_commutator
    {D : RealTimeInterval} {n : ℕ} (S : SolutionOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D) (x : M)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, (S.base.metric (t : ℝ)).inner x (basis i) (basis j) =
      if i = j then (1 : ℝ) else 0)
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 1)
    (a b : Fin n) :
    let g := S.base.metric (t : ℝ)
    let R := fun i j k l => S.base.rm04 (t : ℝ) x
      (vec4 (basis i) (basis j) (basis k) (basis l))
    let Ric := fun i j => metricRicci g x (vec2 (basis i) (basis j))
    let DRic := fun i j k => metricNablaRic g x (vec3 (basis i) (basis j) (basis k))
    let A0 := fun d => A x (fun _ : Fin 1 => basis d)
    let A1 := fun e d => metricNabla0S g A x (vec2 (basis e) (basis d))
    roughLap0SField g (metricNabla0S g A) x (vec2 (basis a) (basis b)) -
      metricNabla0S g (roughLap0SField g A) x (vec2 (basis a) (basis b)) =
      2 * (∑ e : Fin n, ∑ d : Fin n, R e a d b * A1 e d) +
      (∑ d : Fin n, Ric a d * A1 d b) +
      ((∑ d : Fin n, DRic b a d * A0 d) -
        ∑ d : Fin n, DRic d a b * A0 d) := by
  classical
  dsimp only
  have h := roughLap_metricNabla_commutator S t x basis horth A a (fun _ : Fin 1 => b)
  dsimp only at h
  have hs2 (v w : TangentSpace I x) : Fin.cons v (fun _ : Fin 1 => w) = vec2 v w := by
    funext i
    fin_cases i <;> rfl
  simp only [hs2] at h
  have hOutput : Rm04OutputSkewAt (I := I) (S.base.rm04 (t : ℝ) x) :=
    rm04OutputSkew_regular S S.base.rm13 S.base.rm04
      (fun tau => rm13OfSolution S (tau : ℝ))
      (fun tau y => solution_rm04LowersRm13At S (tau : ℝ) y) t x
  have hR (e : Fin n) :
      (∑ c : Fin n, ∑ d : Fin n,
        S.base.rm04 (t : ℝ) x (vec4 (basis e) (basis a) (basis d) (basis c)) *
          covariantTensorSkewAction
            (fun slots => metricNabla0S (S.base.metric (t : ℝ)) A x
              (Fin.cons (basis e) (fun r => basis (slots r)))) c d
            (fun _ : Fin 1 => b)) =
        2 * ∑ d : Fin n,
          S.base.rm04 (t : ℝ) x (vec4 (basis e) (basis a) (basis d) (basis b)) *
            metricNabla0S (S.base.metric (t : ℝ)) A x (vec2 (basis e) (basis d)) := by
    have hh := half_curvature_skew_action_eq_slots
      (fun i j k l => S.base.rm04 (t : ℝ) x
        (vec4 (basis i) (basis j) (basis k) (basis l)))
      (fun slots : Fin 1 → Fin n => metricNabla0S (S.base.metric (t : ℝ)) A x
        (Fin.cons (basis e) (fun r => basis (slots r))))
      (fun i j k l => hOutput (basis i) (basis j) (basis k) (basis l)) e a
      (fun _ : Fin 1 => b)
    simp only [Fin.sum_univ_one, Function.update_eq_const_of_subsingleton,
      Function.const_apply, hs2] at hh
    linarith
  rw [h]
  simp_rw [hR]
  rw [← Finset.mul_sum]
  congr 1
  simp [covariantTensorSkewAction,
    Function.update_eq_const_of_subsingleton, mul_sub, Finset.sum_sub_distrib,
    mul_ite, Finset.sum_ite_irrel]

end RicciFlow.Geometry.Operator
