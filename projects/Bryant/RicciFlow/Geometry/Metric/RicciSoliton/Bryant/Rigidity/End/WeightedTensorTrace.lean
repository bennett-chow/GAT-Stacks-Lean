/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.MetricTrace.Higher
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import DifferentialGeometry.Geometry.Operator.WeightedLaplacian

/-! # Commutation of inverse-metric trace with the weighted rough Laplacian

The connection is the Levi-Civita connection throughout. First and second covariant
derivatives commute with the metric contraction. On the second derivative the two
finite traces are then interchanged.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "TwoField" =>
  Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) 2

/-- The inverse-metric contraction of a covariant two-tensor, as a bundled smooth scalar. -/
def tensorTrace (g : SmoothRiemannianMetric I M) (A : TwoField) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun y => metricTracePair0SAt g (A y), trace02_smooth g A⟩

omit [I.Boundaryless] [T2Space M] in
private theorem trace_in_orthonormal_basis (g : SmoothRiemannianMetric I M) {x : M}
    {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (A : Tensor0SSpace 2 I x) :
    metricTracePair0SAt g A = ∑ i, A (vec2 (I := I) (e i) (e i)) := by
  rw [metricTracePair0SAt_eq_sum_basis g e _ (metricInverseInBasis_of_orthonormal g e he)]
  simp [identityInvMetric, diagonalInvMetric]

/-- The scalar drift Laplacian of the trace equals the trace of the drift rough Laplacian,
using the sign convention `Δ_p = Δ − ∇p·∇`. -/
theorem weightedLaplacian_trace (g : SmoothRiemannianMetric I M) (p : C^∞⟮I, M; ℝ⟯)
    (A : TwoField) (x : M) :
    weightedLaplacian g p (tensorTrace g A) x =
      metricTracePair0SAt g (weightedRoughLaplacian0S g p A x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  let P := gradFun g p x
  let B := tensorTrace g A
  let cov := LeviCivita g
  have hs : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞ := metricCov_smooth g
  let DA := totalNabla0S (I := I) 2 cov A (totalNabla0S_regularity (I := I) 2 cov hs A)
  let D₂ := totalNabla0SFun (I := I) 3 cov DA x
  let D₁ := totalNabla0SFun (I := I) 2 cov A x
  let hInv := metricInverseInBasis_of_orthonormal g e he
  have hgrad : g.inner x P (gradFun g B x) =
      ∑ i, D₁ (vec3 (I := I) P (e i) (e i)) := by
    have h := differential_metricTrace_eq_trace_totalNabla_inBasis cov g
      (LeviCivita_isMetricCompatible g) A e _ hInv P
    rw [inner_gradFun_right]
    simpa only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      differential1FormFun_apply_eq_mvfderiv] using! h
  have hhess (X : TangentSpace I x) :
      hessFun g B x X X = ∑ i, D₂ (vec4 (I := I) X X (e i) (e i)) := by
    have h := nabla2Trace02 cov hs g (LeviCivita_isMetricCompatible g) A e _ hInv X X
    rw [← hessianSec_metricCov_eq_hessFun g B.contMDiff]
    simpa only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] using! h
  have hLap : ΔG g B x = ∑ i, ∑ j, D₂ (vec4 (I := I) (e i) (e i) (e j) (e j)) := by
    calc
      _ = laplacian (LeviCivita g) g B x := (laplacian_levi_eq g B.contMDiff x).symm
      _ = _ := (laplacian_eq_sum_hessFun g B B.contMDiff x e he).trans
        (Finset.sum_congr rfl (fun i _ => hhess (e i)))
  have hrough (i) : roughLap0STensor g D₂ (vec2 (I := I) (e i) (e i)) =
      ∑ j, D₂ (vec4 (I := I) (e j) (e j) (e i) (e i)) := by
    rw [roughLap0STensor_apply, metricTraceFirstTwo0SAt_eq_sum_basis g e _ hInv]
    simp only [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg D₂
    funext k
    fin_cases k <;> rfl
  have hdrift (i) : tensor0SCurry (I := I) 2 x D₁ P (vec2 (I := I) (e i) (e i)) =
      D₁ (vec3 (I := I) P (e i) (e i)) := by
    rw [tensor0S_curry_apply_cons]
    apply congrArg D₁
    funext k
    fin_cases k <;> rfl
  change weightedLaplacian g p B x =
    metricTracePair0SAt g (roughLap0STensor g D₂ - tensor0SCurry (I := I) 2 x D₁ P)
  rw [weightedLaplacian_apply, show gradFun g p x = P from rfl, hLap, hgrad,
    metricTracePair0SAt_sub, trace_in_orthonormal_basis g e he,
    trace_in_orthonormal_basis g e he]
  simp only [hrough, hdrift]
  exact congrArg (· - _) Finset.sum_comm

end BryantBlueprint
