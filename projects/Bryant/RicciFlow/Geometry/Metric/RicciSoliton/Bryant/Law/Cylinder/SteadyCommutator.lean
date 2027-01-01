/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.DriftCancellation

/-! # The weighted commutator on a steady gradient soliton

For every covariant rank the divergence-of-curvature term cancels the drift
curvature by the weighted Bianchi identity. The Ricci term on the derivative
slot cancels the Hessian of the soliton potential. The remaining term is linear
in curvature and the first covariant derivative of the tensor. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {p : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

omit [T3Space M] [IsManifold I₄ ∞ M] in
private theorem trace_cons {x : M} {k : ℕ} (a b : TangentSpace I₄ x)
    (vs : Fin k → TangentSpace I₄ x) :
    metricTraceInput (I := I₄) a b vs = Fin.cons a (Fin.cons b vs) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

/-- The commutator of the weighted rough Laplacian with a single covariant
derivative on a steady soliton, including every original covariant slot. -/
theorem steady_weighted_commutator (hs : gradientRicciSoliton g p 0)
    {k : ℕ} (A : Field k) (x : M) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v : TangentSpace I₄ x) (vs : Fin k → TangentSpace I₄ x) :
    let D := metricNabla0S g A
    weightedRoughLaplacian0S g p D x (Fin.cons v vs) -
        metricNabla0S g (weightedRoughField g p A) x (Fin.cons v vs) =
      -2 * ∑ i, ∑ j, D x (Fin.cons (e i)
        (Function.update vs j (riemannOp (LeviCivita g) x (e i) v (vs j)))) := by
  let X := gradFun g p x
  let F := parallelTestField g x
  let R := riemannOp (LeviCivita g) x
  let D := metricNabla0S g A
  let S := metricNabla0S g D x
  let T := metricNabla0S g (metricNabla0S g D) x
  let J (i : Fin 4) (j : Fin k) := D x (Fin.cons (e i) (Function.update vs j (R (e i) v (vs j))))
  let L (j : Fin k) := (A x).toMultilinearMap.toLinearMap vs j
  let P := (D x).toMultilinearMap.toLinearMap (Fin.cons (0 : TangentSpace I₄ x) vs) 0
  let Z (i : Fin 4) (j : Fin k) :=
    (LeviCivita g) (curvatureSlot g (F (e i)) (F v) (F (vs j))) x (e i)
  have hP (u : TangentSpace I₄ x) : P u = D x (Fin.cons u vs) := by
    change D x (Function.update (Fin.cons 0 vs) 0 u) = _
    congr 1
    funext i
    cases i using Fin.cases <;> simp
  have hF (w : TangentSpace I₄ x) : F w x = w := (parallelTestField_spec g x w).1
  have hD (w d : TangentSpace I₄ x) : (LeviCivita g) (F w) x d = 0 :=
    congrArg (fun L : TangentSpace I₄ x →L[ℝ] TangentSpace I₄ x => L d)
      (parallelTestField_spec g x w).2
  have hc (i : Fin 4) :
      T (metricTraceInput (I := I₄) (e i) (e i) (Fin.cons v vs)) -
      T (Fin.cons v (metricTraceInput (I := I₄) (e i) (e i) vs)) =
      -(∑ j, J i j) - (∑ j, J i j) - P (R (e i) v (e i)) - (∑ j, L j (Z i j)) := by
    have hin := inner_third_commutator g A x (e i) (F (e i)) (F v) (fun j => F (vs j))
      (hD _ _) (hD _ _) (fun j => hD _ _)
    simp only [hF, curvatureSlot_apply, Finset.sum_add_distrib] at hin
    have hout := outer_third_commutator g A x (e i) v (e i) vs
    simp only [trace_cons] at hin hout ⊢
    change T (Fin.cons (e i) (Fin.cons (e i) (Fin.cons v vs))) -
      T (Fin.cons (e i) (Fin.cons v (Fin.cons (e i) vs))) =
        -((∑ j, J i j) + ∑ j, L j (Z i j)) at hin
    rw [hP]
    change T (Fin.cons (e i) (Fin.cons v (Fin.cons (e i) vs))) -
      T (Fin.cons v (Fin.cons (e i) (Fin.cons (e i) vs))) =
        -(D x (Fin.cons (R (e i) v (e i)) vs) + ∑ j, J i j) at hout
    linarith only [hin,hout]
  have htr : (∑ i, P (R (e i) v (e i))) = P ((LeviCivita g) (gradG g p) x v) := by
    rw [← map_sum, steady_cov_grad_eq_neg_ricEndo hs]
    exact congrArg P (sum_riemannOp_eq_neg_ricEndo g x e he v)
  have hdv : (∑ i, ∑ j, L j (Z i j)) = ∑ j, L j (R X v (vs j)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← map_sum]
    exact congrArg (L j) (curvatureSlot_weighted_divergence hs x e he v (vs j))
  have hswap := metricNabla2_comm_apply g A x X v vs
  change S (metricTraceInput (I := I₄) X v vs) - S (metricTraceInput v X vs) =
    -(∑ j, L j (R X v (vs j))) at hswap
  dsimp only
  rw [weighted_commutator_frame g p A x e he]
  change (∑ i, (T _ - T _)) + (S _ - S _) + D x _ = _
  rw [Finset.sum_congr rfl (fun i _ => hc i)]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [htr, hdv, hP]
  simp only [trace_cons] at hswap ⊢
  change _ + (S (Fin.cons v (Fin.cons X vs)) - S (Fin.cons X (Fin.cons v vs))) +
    D x _ = -2 * ∑ i, ∑ j, J i j
  linarith only [hswap]

end BryantLaw
