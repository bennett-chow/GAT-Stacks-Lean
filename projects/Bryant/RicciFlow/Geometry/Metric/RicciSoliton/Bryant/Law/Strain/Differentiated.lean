/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Commutation
import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.SlotPermutation

/-! # Differentiating the Ricci identity on the dual of a vector field

The derivative of the curvature action produces two terms, the derivative of the
curvature paired with the field and the curvature paired with its first derivative.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.TensorLieDeriv DifferentialGeometry.Integral.DivergenceTheorem
local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature.CovariantDerivative

omit [I.Boundaryless] in
/-- A permutation of tensor slots commutes with covariant differentiation and leaves
the derivative slot first. -/
theorem metricNabla_domDomCongr_apply {s t : ℕ} (g : SmoothRiemannianMetric I M)
    (e : Fin s ≃ Fin t) (A : Field s) (x : M) (v : TangentSpace I x)
    (vs : Fin t → TangentSpace I x) :
    metricNabla0S g (Tensor0SField.domDomCongr ∞ e A) x (Fin.cons v vs) =
      metricNabla0S g A x (Fin.cons v (vs ∘ e)) := by
  rw [metricNabla0S_apply, totalNabla0SFun_domDomCongr, Tensor0SSpace.domDomCongr_apply]
  simp only [cons_apply_frontExtendEquiv]
  rfl

private def rotateRmSlots : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv := by decide
  right_inv := by decide

private def swapDerivatives : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Raw second covariant derivatives of the dual one-form commute up to curvature. -/
theorem metricNabla2_metricDual_comm (g : SmoothRiemannianMetric I M)
    (U : Vec) (x : M) (a b c : TangentSpace I x) :
    let B := metricNabla0S g (metricNabla0S g (metricDualOneForm g U)) x
    B (vec3 (I := I) a b c) - B (vec3 (I := I) b a c) =
      -metricRm04StandardAt g x a b c (U x) := by
  let α := metricDualOneForm g U
  have h := metricNabla2_comm_apply g α x a b (fun _ : Fin 1 => c)
  have hvs (v w : TangentSpace I x) : metricTraceInput (I := I) v w (fun _ : Fin 1 => c) =
      vec3 (I := I) v w c := by funext i; fin_cases i <;> rfl
  rw [hvs, hvs, Fin.sum_univ_one] at h
  let W := riemannOp (LeviCivita g) x a b c
  have hu : Function.update (fun _ : Fin 1 => c) 0 W = fun _ => W := by
    funext i
    fin_cases i
    simp
  change _ - _ = -(α x (Function.update (fun _ : Fin 1 => c) 0 W)) at h
  rw [hu, show α x (fun _ => W) = _ from metricDualOneForm_apply g U x W] at h
  rw [CheegerGromovCompactness.metricRm04StandardAt_eq_inner_riemannOp]
  exact h

/-- The once differentiated Ricci identity for a dual vector field. The slot paired
with the field remains arbitrary, so this identity retains the full derivative of
curvature needed in the Lie strain computation. -/
theorem metricNabla3_metricDual_comm_inner (g : SmoothRiemannianMetric I M)
    (U : Vec) (x : M) (d a b c : TangentSpace I x) :
    let B := metricNabla0S g (metricNabla0S g (metricDualOneForm g U))
    let C := metricNabla0S g B x
    C (Fin.cons d (vec3 (I := I) a b c)) - C (Fin.cons d (vec3 (I := I) b a c)) =
      -(metricNabla0S g (metricRm04 g) x (Fin.cons d (vec4 (I := I) a b c (U x))) +
        metricRm04StandardAt g x a b c ((LeviCivita g) U x d)) := by
  let B := metricNabla0S g (metricNabla0S g (metricDualOneForm g U))
  let S := Tensor0SField.domDomCongr ∞ swapDerivatives B
  let R := Tensor0SField.domDomCongr ∞ rotateRmSlots (metricRm04 g)
  let vs := vec3 (I := I) a b c
  have hrot {y : M} (v : TangentSpace I y) (ss : Fin 3 → TangentSpace I y) :
      Fin.cons v ss ∘ rotateRmSlots = vec4 (I := I) (ss 0) (ss 1) (ss 2) v := by
    funext i
    fin_cases i <;> rfl
  have hswap {y : M} (ss : Fin 3 → TangentSpace I y) :
      ss ∘ swapDerivatives = vec3 (I := I) (ss 1) (ss 0) (ss 2) := by
    funext i
    fin_cases i <;> rfl
  have h : S = B + partialEval0SField R U := by
    apply DFunLike.ext _ _ fun y => tensor0SSpace_ext (I := I) 3 y ?_
    intro ss
    change Tensor0SField.domDomCongr ∞ swapDerivatives B y ss =
      (B y + partialEval0SField R U y) ss
    rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply, Tensor0SSpace.add_apply,
      partialEval0SField_apply, tensor0S_curry_apply_cons]
    change B y (ss ∘ swapDerivatives) =
      B y ss + Tensor0SField.domDomCongr ∞ rotateRmSlots (metricRm04 g) y (Fin.cons (U y) ss)
    rw [hswap, Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
    change _ = _ + metricRm04 g y (Fin.cons (U y) ss ∘ rotateRmSlots)
    rw [hrot]
    have hs : ss = vec3 (I := I) (ss 0) (ss 1) (ss 2) := by funext i; fin_cases i <;> rfl
    have hc := metricNabla2_metricDual_comm g U y (ss 0) (ss 1) (ss 2)
    change B y _ - B y _ = -(metricRm04 g y _) at hc
    rw [← hs] at hc
    linarith only [hc]
  have hd := congrArg (fun T : Field 3 => metricNabla0S g T x (Fin.cons d vs)) h
  change metricNabla0S g (Tensor0SField.domDomCongr ∞ swapDerivatives B) x _ = _ at hd
  rw [metricNabla_domDomCongr_apply, metricNabla0S_add] at hd
  change _ = (metricNabla0S g B x + metricNabla0S g (partialEval0SField R U) x) _ at hd
  rw [Tensor0SSpace.add_apply, metricNabla_partialEval, hswap] at hd
  change _ = _ + (metricNabla0S g (Tensor0SField.domDomCongr ∞ rotateRmSlots (metricRm04 g)) x
    (Fin.cons d (Fin.cons (U x) vs)) + R x (Fin.cons ((LeviCivita g) U x d) vs)) at hd
  rw [metricNabla_domDomCongr_apply, hrot, show R x = _ from
    Tensor0SField.domDomCongr_apply ∞ rotateRmSlots (metricRm04 g) x,
    Tensor0SSpace.domDomCongr_apply] at hd
  change _ = _ + (_ + metricRm04 g x (Fin.cons ((LeviCivita g) U x d) vs ∘ rotateRmSlots)) at hd
  rw [hrot] at hd
  change metricNabla0S g B x _ - metricNabla0S g B x _ =
    -(metricNabla0S g (metricRm04 g) x _ + metricRm04 g x _)
  change metricNabla0S g B x (Fin.cons d (vec3 (I := I) b a c)) =
    metricNabla0S g B x (Fin.cons d (vec3 (I := I) a b c)) +
    (metricNabla0S g (metricRm04 g) x (Fin.cons d (vec4 (I := I) a b c (U x))) +
      metricRm04 g x (vec4 (I := I) a b c ((LeviCivita g) U x d))) at hd
  linarith only [hd]

end BryantBlueprint
