/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopField
import DifferentialGeometry.Geometry.Connection.LocalFrameRegularity

/-! # The induced derivative of the constructed top field -/
noncomputable section
open Filter Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- In a synchronous horizontal frame the induced derivative coordinates of
the actual coefficient field are exactly the scalar coefficient derivatives. -/
theorem topCoefficientsField_induced_derivative_inner
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (u : Fin 3 → C^∞⟮I, M; ℝ⟯) (V : TangentSpace I x) (j : Fin 3) :
    g.inner x
      (normalComplementCov g (fun y => G.normal y)
        (fun y => topCoefficientsField G.horizontal u y) x V) (G.horizontal j x) =
      mvfderiv I (u j) x V := by
  classical
  have hON := G.orthonormal_germ.self_of_nhds
  have hnormal a : g.inner x (G.normal x) (G.horizontal a x) = 0 := by
    rw [g.symm]
    exact hON.2.1 a
  have hterm a : metricCov g (fun y => u a y • G.horizontal a y) x V =
      u a x • metricCov g (fun y => G.horizontal a y) x V +
        mvfderiv I (u a) x V • G.horizontal a x := by
    exact congrArg (fun L => L V) ((metricCov g).isCovariantDerivativeOnUniv.leibniz
      (σ := fun y => G.horizontal a y) (g := (u a : M → ℝ))
      (G.horizontal a).mdifferentiableAt ((u a).contMDiff.mdifferentiableAt (by simp)))
  have hs := covariantDerivative_finset_sum_tangent (metricCov g) Finset.univ
    (fun a y => u a y • G.horizontal a y) V (fun a =>
      ((u a).contMDiff.mdifferentiableAt (by simp)).smul_section
        (G.horizontal a).mdifferentiableAt)
  change metricCov g (fun y => topCoefficientsField G.horizontal u y) x V =
    ∑ a, metricCov g (fun y => u a y • G.horizontal a y) x V at hs
  unfold normalComplementCov normalComplementProjection
  rw [hs]
  simp [hterm, G.synchronous V, map_sum, map_smul, _root_.smul_apply,
    smul_eq_mul, hnormal, hON.2.2]

omit [T2Space M] in
/-- The full induced derivative norm is the sum of squared coefficient
derivatives in the genuine synchronous horizontal frame. -/
theorem topCoefficientsField_induced_derivative_normSq
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (hdim : Module.finrank ℝ E = 4)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (u : Fin 3 → C^∞⟮I, M; ℝ⟯) (V : TangentSpace I x) :
    let D := normalComplementCov g (fun y => G.normal y)
      (fun y => topCoefficientsField G.horizontal u y) x V
    g.inner x D D = ∑ j, (mvfderiv I (u j) x V) ^ 2 := by
  classical
  intro D
  have hON := G.orthonormal_germ.self_of_nhds
  let e : Fin 4 → TangentSpace I x := Fin.cons (G.normal x) (fun j => G.horizontal j x)
  have he : ∀ a b, g.inner x (e a) (e b) = if a = b then 1 else 0 := by
    intro a b
    refine Fin.cases ?_ (fun a => ?_) a
    · refine Fin.cases ?_ (fun b => ?_) b
      · simpa [e] using hON.1
      · change g.inner x (G.normal x) (G.horizontal b x) =
          if (0 : Fin 4) = b.succ then 1 else 0
        rw [ite_eq_right (Ne.symm (Fin.succ_ne_zero b)), g.symm]
        exact hON.2.1 b
    · refine Fin.cases ?_ (fun b => ?_) b
      · simpa [e] using hON.2.1 a
      · simpa [e] using hON.2.2 a b
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin,
      (tangentSpaceModelContinuousLinearEquiv (I := I) x).toLinearEquiv.finrank_eq]
    exact hdim.symm
  have hz : g.inner x (G.normal x) D = 0 := by
    rw [g.symm]
    exact normalComplementProjection_orthogonal g x (G.normal x) _ hON.1
  have hcoord j : g.inner x (G.horizontal j x) D = mvfderiv I (u j) x V := by
    rw [g.symm]
    exact topCoefficientsField_induced_derivative_inner g f x b G u V j
  rw [Riemannian.inner_self_eq_sum_sq g x hcard e he D, Fin.sum_univ_succ]
  simp only [e, Fin.cons_zero, Fin.cons_succ, hz, zero_pow (by decide : 2 ≠ 0), zero_add,
    hcoord]

end RicciFlow.VolumeDichotomy
