/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovariantNorm
import RicciFlow.Geometry.Operator.SquareRoot
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci

/-!
# Ricci cancellation for one-form heat

These statements use the actual Levi-Civita rough Laplacian and tensor norms.
The heat equation is written as rough Laplacian minus Ricci action. Identifying
this operator with the exterior Hodge Laplacian is a separate geometric theorem.
No sign condition on Ricci curvature enters the cancellation.
-/

noncomputable section
open Filter
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RSTensor
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The cotangent Ricci action pairs as the Ricci form of the two sharp vectors. -/
theorem oneForm_ricci_action_pairing (g : SmoothRiemannianMetric I M) (x : M)
    (α β : Tensor0SSpace 1 I x) :
    inner0S g x 1 (covariantEndomorphismAction0S α (ricciSharp g x)) β =
      ricciTensor g x (cotangentSharp g x α) (cotangentSharp g x β) := by
  rw [inner0S_one_eq_cotangent, cotangentInner_eq_sharp, cotangentSharp_inner]
  simp only [cotangentToDual_apply, covariantEndomorphismAction0S_apply,
    Fin.sum_univ_one]
  have he : Function.update (fun _ : Fin 1 => cotangentSharp g x β) 0
      (ricciSharp g x (cotangentSharp g x β)) =
      fun _ : Fin 1 => ricciSharp g x (cotangentSharp g x β) := by
    funext i
    fin_cases i
    simp
  rw [he]
  rw [← cotangentToDual_apply, ← cotangentSharp_inner, inner_ricciSharp_right]
  exact ricciTensor_symm g x _ _

/-- The cotangent Ricci action contributes the Ricci quadratic form of its sharp. -/
theorem oneForm_ricci_action_inner (g : SmoothRiemannianMetric I M) (x : M)
    (α : Tensor0SSpace 1 I x) :
    inner0S g x 1 (covariantEndomorphismAction0S α (ricciSharp g x)) α =
      ricciTensor g x (cotangentSharp g x α) (cotangentSharp g x α) :=
  oneForm_ricci_action_pairing g x α α

/-- Time variation of the actual cotangent norm cancels the Ricci potential. -/
theorem oneForm_heat_norm_time_derivative
    (g : ℝ → SmoothRiemannianMetric I M)
    (alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1) {t : ℝ} {x : M}
    (hg : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (halpha : ∀ v : TangentSpace I x, HasDerivAt
      (fun r => alpha r x (fun _ : Fin 1 => v))
      ((roughLap0SField (g t) (alpha t) x -
        covariantEndomorphismAction0S (alpha t x) (ricciSharp (g t) x))
          (fun _ : Fin 1 => v)) t) :
    HasDerivAt (fun r => normSq0S (g r) x 1 (alpha r x))
      (2 * inner0S (g t) x 1 (roughLap0SField (g t) (alpha t) x) (alpha t x)) t := by
  have hmetric : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w)
        (-2 * metricRicciAt (g t) x (fun a : Fin 2 => if a = 0 then v else w)) t := by
    intro v w
    change HasDerivAt _ (-2 * metricRicciAt (g t) x (vec2 v w)) t
    rw [metricRicciAt_apply_eq_ricciTensor]
    exact hg v w
  have h := hasDerivAt_normSq0S_one_of_metric_variation g (metricRicciAt (g t) x)
    (fun r => alpha r x) _ hmetric halpha
  refine h.congr_deriv ?_
  rw [inner0S_sub_left, oneForm_ricci_action_inner]
  rw [show (fun a : Fin 2 => if a = 0 then cotangentSharp (g t) x (alpha t x)
      else cotangentSharp (g t) x (alpha t x)) =
      vec2 (cotangentSharp (g t) x (alpha t x)) (cotangentSharp (g t) x (alpha t x)) from rfl,
    metricRicciAt_apply_eq_ricciTensor]
  ring

/-- Exact norm evolution for the one-form rough-minus-Ricci heat equation. -/
theorem oneForm_heat_norm_evolution
    (g : ℝ → SmoothRiemannianMetric I M)
    (alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1) {t : ℝ} {x : M}
    (hg : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (halpha : ∀ v : TangentSpace I x, HasDerivAt
      (fun r => alpha r x (fun _ : Fin 1 => v))
      ((roughLap0SField (g t) (alpha t) x -
        covariantEndomorphismAction0S (alpha t x) (ricciSharp (g t) x))
          (fun _ : Fin 1 => v)) t) :
    HasDerivAt (fun r => normSq0S (g r) x 1 (alpha r x))
      (ΔG (g t) ⟨fun y => normSq0S (g t) y 1 (alpha t y), normSq0S_smooth (g t) (alpha t)⟩ x -
        2 * normSq0S (g t) x 2 (metricNabla0S (g t) (alpha t) x)) t := by
  rw [laplacian_normSq_covariant_tensor, add_sub_cancel_right]
  exact oneForm_heat_norm_time_derivative g alpha hg halpha

/-- Regularizing the norm retains an explicit nonpositive heat defect. -/
theorem oneForm_heat_regularized_norm_bound
    (g : ℝ → SmoothRiemannianMetric I M)
    (alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1) {t : ℝ} {x : M}
    (hg : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ha : ∀ v : TangentSpace I x, HasDerivAt
      (fun r => alpha r x (fun _ : Fin 1 => v))
      ((roughLap0SField (g t) (alpha t) x -
        covariantEndomorphismAction0S (alpha t x) (ricciSharp (g t) x))
          (fun _ : Fin 1 => v)) t)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    deriv (fun r => Real.sqrt (epsilon ^ 2 + normSq0S (g r) x 1 (alpha r x))) t -
      laplacian (LeviCivita (g t)) (g t)
        (fun y => Real.sqrt (epsilon ^ 2 + normSq0S (g t) y 1 (alpha t y))) x ≤
      -(epsilon ^ 2 * normSq0S (g t) x 2 (metricNabla0S (g t) (alpha t) x)) /
        Real.sqrt (epsilon ^ 2 + normSq0S (g t) x 1 (alpha t x)) ^ 3 := by
  let N := fun r y => normSq0S (g r) y 1 (alpha r y)
  let D := normSq0S (g t) x 2 (metricNabla0S (g t) (alpha t) x)
  let v := fun y => epsilon ^ 2 + N t y
  have hN : ContMDiff I 𝓘(ℝ, ℝ) ∞ (N t) := normSq0S_smooth (g t) (alpha t)
  have hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v := contMDiff_const.add hN
  have hn : 0 ≤ N t x := normSq0S_nonneg (g t) x 1 (alpha t x)
  have hp : 0 < v x := add_pos_of_pos_of_nonneg (sq_pos_of_pos hepsilon) hn
  have hs : 0 < Real.sqrt (v x) := Real.sqrt_pos.mpr hp
  have hs2 : Real.sqrt (v x) ^ 2 = epsilon ^ 2 + N t x := Real.sq_sqrt hp.le
  have hd := oneForm_heat_norm_evolution g alpha hg ha
  rw [← laplacian_levi_eq (g t) hN x] at hd
  have ht := ((hd.const_add (epsilon ^ 2)).sqrt hp.ne').deriv
  have hl := laplacian_sqrt_of_pos (g t) hv hp
  have hlv : laplacian (LeviCivita (g t)) (g t) v x =
      laplacian (LeviCivita (g t)) (g t) (N t) x :=
    laplacian_add_const (LeviCivita (g t)) (g t) (epsilon ^ 2)
      (Eventually.of_forall fun _ => hN.mdifferentiableAt (by simp))
      (gradientFun_mdiffAt (g t) hN x)
  have hgrad : gradientFun (g t) v x = gradientFun (g t) (N t) x := by
    rw [show v = fun y => epsilon ^ 2 + N t y from rfl,
      gradientFun_add (g t) mdifferentiableAt_const (hN.mdifferentiableAt (by simp)),
      gradientFun_const, zero_add]
  rw [hlv, hgrad] at hl
  have hk := gradient_normSq_covariant_tensor_le (g t) (alpha t) x
  change (g t).inner x (gradientFun (g t) (N t) x) (gradientFun (g t) (N t) x) ≤
    4 * N t x * D at hk
  change deriv (fun r => Real.sqrt (epsilon ^ 2 + N r x)) t -
    laplacian (LeviCivita (g t)) (g t) (fun y => Real.sqrt (v y)) x ≤
    -(epsilon ^ 2 * D) / Real.sqrt (v x) ^ 3
  rw [ht, hl]
  change (laplacian (LeviCivita (g t)) (g t) (N t) x - 2 * D) /
    (2 * Real.sqrt (v x)) -
    (laplacian (LeviCivita (g t)) (g t) (N t) x / (2 * Real.sqrt (v x)) -
      (g t).inner x (gradientFun (g t) (N t) x) (gradientFun (g t) (N t) x) /
        (4 * Real.sqrt (v x) ^ 3)) ≤ -(epsilon ^ 2 * D) / Real.sqrt (v x) ^ 3
  apply (le_div_iff₀ (pow_pos hs 3)).mpr
  field_simp
  rw [hs2]
  nlinarith only [hk]

end RicciFlow.Geometry.Flow
