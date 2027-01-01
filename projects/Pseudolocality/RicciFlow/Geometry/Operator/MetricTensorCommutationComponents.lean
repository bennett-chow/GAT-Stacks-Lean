/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.MetricTensorCommutation
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.ActualEvolution

/-! # Actual canonical tensor commutators in an orthonormal basis -/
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

/-- Differentiated Ricci commutation for actual canonical tensor derivatives.
No commutation identity is assumed as an additional input. -/
theorem metricNabla0S_differentiated_components
    {D : RealTimeInterval} {n q : ℕ} (S : SolutionOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D) (x : M)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, (S.base.metric (t : ℝ)).inner x (basis i) (basis j) =
      if i = j then (1 : ℝ) else 0)
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) q) :
    differentiatedTensorRicciIdentityComponents
      (fun a b c d => S.base.rm04 (t : ℝ) x (vec4 (basis a) (basis b) (basis c) (basis d)))
      (fun e a b c d => nablaRm04Field S (t : ℝ) x
        (vec5 (basis e) (basis a) (basis b) (basis c) (basis d)))
      (fun slots => A x (fun r => basis (slots r)))
      (fun e slots => metricNabla0S (S.base.metric (t : ℝ)) A x
        (Fin.cons (basis e) (fun r => basis (slots r))))
      (fun e a b slots =>
        metricNabla0S (S.base.metric (t : ℝ))
          (metricNabla0S (S.base.metric (t : ℝ))
            (metricNabla0S (S.base.metric (t : ℝ)) A)) x
          (Fin.cons (basis e) (Fin.cons (basis a)
            (Fin.cons (basis b) (fun r => basis (slots r)))))) := by
  let g := S.base.metric (t : ℝ)
  have hDA : TotalNabla0SRealizes (𝕜 := ℝ) (I := I) q
      (S.family.connection (t : ℝ)) A (metricNabla0S g A) := by
    exact totalNabla0S_realizes (𝕜 := ℝ) (I := I) q (metricCov g) A
      (totalNabla0S_regularity q (metricCov g) (metricCov_smooth g) A)
  have hD3 : TotalNabla0SRealizes (𝕜 := ℝ) (I := I) (q + 2)
      (S.family.connection (t : ℝ)) (metricNabla0S g (metricNabla0S g A))
      (metricNabla0S g (metricNabla0S g (metricNabla0S g A))) := by
    exact totalNabla0S_realizes (𝕜 := ℝ) (I := I) (q + 2) (metricCov g)
      (metricNabla0S g (metricNabla0S g A))
      (totalNabla0S_regularity (q + 2) (metricCov g) (metricCov_smooth g)
        (metricNabla0S g (metricNabla0S g A)))
  have hOutput : Rm04OutputSkewAt (I := I) (S.base.rm04 (t : ℝ) x) :=
    rm04OutputSkew_regular S S.base.rm13 S.base.rm04
      (fun tau => rm13OfSolution S (tau : ℝ))
      (fun tau y => solution_rm04LowersRm13At S (tau : ℝ) y) t x
  have hNablaSymm : NablaRmSymmAt (I := I) (nablaRm04Field S (t : ℝ) x) := by
    simpa [nablaRm04Field, SolutionOn.family, SolutionFamily.connection,
      SolutionFamily.rm04, metricCov, metricRm04,
      DifferentialGeometry.Geometry.Curvature.metricCov,
      DifferentialGeometry.Geometry.Curvature.metricRm04] using
      (levi_civita_covariant_riemann_symmetries (I := I) (M := M) g (x := x))
  exact differentiatedTensorRicciIdentityComponents_of_orthonormalBasis
    S t x basis horth A (metricNabla0S g A)
    (metricNabla0S g (metricNabla0S g A))
    (metricNabla0S g (metricNabla0S g (metricNabla0S g A))) hDA hD3
    (fun y => metricNabla0S_ricciIdentity g A y)
    (fun a b c d => hOutput (basis a) (basis b) (basis c) (basis d))
    (fun e a b c d => hNablaSymm.1
      (basis e) (basis a) (basis b) (basis c) (basis d))

/-- The gradient Ricci commutator also holds for these same canonical jets. -/
theorem metricNabla0S_gradient_components
    {D : RealTimeInterval} {n q : ℕ} (S : SolutionOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D) (x : M)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, (S.base.metric (t : ℝ)).inner x (basis i) (basis j) =
      if i = j then (1 : ℝ) else 0)
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) q) :
    tensorGradientRicciIdentityComponents
      (fun a b c d => S.base.rm04 (t : ℝ) x (vec4 (basis a) (basis b) (basis c) (basis d)))
      (fun e slots => metricNabla0S (S.base.metric (t : ℝ)) A x
        (Fin.cons (basis e) (fun r => basis (slots r))))
      (fun e f d slots =>
        metricNabla0S (S.base.metric (t : ℝ))
          (metricNabla0S (S.base.metric (t : ℝ))
            (metricNabla0S (S.base.metric (t : ℝ)) A)) x
          (Fin.cons (basis e) (Fin.cons (basis f)
            (Fin.cons (basis d) (fun r => basis (slots r)))))) := by
  let g := S.base.metric (t : ℝ)
  have hOutput : Rm04OutputSkewAt (I := I) (S.base.rm04 (t : ℝ) x) :=
    rm04OutputSkew_regular S S.base.rm13 S.base.rm04
      (fun tau => rm13OfSolution S (tau : ℝ))
      (fun tau y => solution_rm04LowersRm13At S (tau : ℝ) y) t x
  exact tensorGradientRicciIdentityComponents_of_orthonormalBasis g
    (S.base.rm13 (t : ℝ)) (S.base.rm04 (t : ℝ) x)
    (solution_rm04LowersRm13At S (t : ℝ) x) basis horth
    (metricNabla0S g A x) (metricNabla0S g (metricNabla0S g (metricNabla0S g A)) x)
    (metricNabla0S_ricciIdentity g (metricNabla0S g A) x)
    (fun a b c d => hOutput (basis a) (basis b) (basis c) (basis d))

end RicciFlow.Geometry.Operator
