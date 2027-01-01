/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.CoordinateGradient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.MetricDual

/-! # The metric-dual derivative of a linear vector field in Euclidean coordinates -/

noncomputable section
open Manifold Filter Set Topology
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Vec" => Cₛ^∞⟮I₄; Cart, (TangentSpace I₄ : Cart → Type _)⟯

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
-- The fixed model tangent slots unfold through both sides of the covariant derivative.
private theorem linear_dual_component (g : SmoothRiemannianMetric I₄ Cart)
    (A : Cart →L[ℝ] Cart) (U : Vec) (hU : ∀ z, U z = A z) (x u v : Cart) :
    let G := euclideanGram g
    metricNabla0S g (metricDualOneForm g U) x (vec2 (I := I₄) u v) =
      fderiv ℝ G x u (A x) v + G x (A u) v - G x (A x) (coordinateConnection G u v x) := by
  let G := euclideanGram g
  let α := metricDualOneForm g U
  let vv : Fin 1 → Cart := fun _ => v
  have he (z : Cart) (w : Cart) : α z (fun _ => w) = G z (A z) w :=
    (metricDualOneForm_apply g U z w).trans
      (congrArg (fun a => g.inner z a w) (hU z))
  have hv : modelCovComponent g α 0 vv = fun z => G z (A z) v := funext fun z => he z v
  have hd := fderiv_modelCovComponent g α 0 vv x u
  have hg : DifferentiableAt ℝ G x :=
    (contDiff_metric_inner g).contDiffAt.differentiableAt (by simp)
  have hb := ((hg.hasFDerivAt.clm_apply A.hasFDerivAt).clm_apply (hasFDerivAt_const v x)).fderiv
  let _ : Unique (Fin (1 + 0)) := inferInstanceAs (Unique (Fin 1))
  rw [hv,hb,Fintype.sum_unique] at hd
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add] at hd
  let Γ := coordinateConnection G u v x
  have hu : Function.update vv (default : Fin 1) Γ = fun _ => Γ :=
    funext fun i => by have hi : i = default := Subsingleton.elim ..; subst i; simp
  have hv₂ : Fin.cons u vv = vec2 (I := I₄) (x := x) u v := funext fun i => by fin_cases i <;> rfl
  change _ = metricNabla0S g α x (Fin.cons u vv) + α x (Function.update vv default Γ) at hd
  rw [hu,hv₂,he] at hd
  change _ = fderiv ℝ G x u (A x) v + G x (A u) v - G x (A x) Γ
  linarith only [hd]

set_option backward.isDefEq.respectTransparency false in
/-- On the unit sphere the derivative of a linear angular field is bounded
using only the metric, its first derivative, and the inverse ellipticity constant. -/
theorem norm_linear_dual_gradient_le (g : SmoothRiemannianMetric I₄ Cart)
    (A : Cart →L[ℝ] Cart) (U : Vec) (hU : ∀ z, U z = A z) (x : Cart) (hx : ‖x‖ = 1)
    {J G D : ℝ} (hJ : 0 ≤ J) (hG : ‖euclideanGram g x‖ ≤ G)
    (hd : ‖fderiv ℝ (euclideanGram g) x‖ ≤ D)
    (hell : ∀ v : Cart, ‖v‖^2 ≤ J * euclideanGram g x v v) :
    √(normSq0S g x 2 (metricNabla0S g (metricDualOneForm g U) x)) ≤
      4 * (D * √J * ‖A‖ * √J + G * (‖A‖ * √J) * √J +
        G * ‖A‖ * (J * (3/2 * D * √J * √J))) := by
  let H := euclideanGram g
  let d := fderiv ℝ H x
  have hG₀ : 0 ≤ G := (norm_nonneg _).trans hG
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans hd
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hnorm (i) : ‖b i‖ ≤ √J := by
    have h := hell (b i)
    have hu : euclideanGram g x (b i) (b i) = 1 := by
      change g.inner x (b i) (b i) = 1
      simpa using hb i i
    rw [hu, mul_one] at h
    exact (Real.le_sqrt (norm_nonneg _) hJ).mpr h
  have hxA : ‖A x‖ ≤ ‖A‖ := by simpa only [hx, mul_one] using A.le_opNorm x
  let L := D * √J * ‖A‖ * √J + G * (‖A‖ * √J) * √J +
    G * ‖A‖ * (J * (3/2 * D * √J * √J))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let T := metricNabla0S g (metricDualOneForm g U) x
  have bound (i j) : |T (vec2 (I := I₄) (b i) (b j))| ≤ L := by
    let u := b i
    let v := b j
    let Γ := coordinateConnection H u v x
    have hΓ : ‖Γ‖ ≤ J*(3/2*D*√J*√J) := by
      apply (coordinateConnection_norm_le H x u v hJ hell).trans
      gcongr <;> first | exact hnorm i | exact hnorm j
    have hv : ‖d u‖ ≤ D * √J := (d.le_opNorm u).trans (mul_le_mul hd (hnorm i) (norm_nonneg _) hD₀)
    have h₁ : ‖d u (A x) v‖ ≤ D * √J * ‖A‖ * √J := by
      apply ((d u).le_opNorm₂ (A x) v).trans
      gcongr
      exact hnorm j
    have huA : ‖A u‖ ≤ ‖A‖ * √J := (A.le_opNorm u).trans
      (mul_le_mul_of_nonneg_left (hnorm i) (norm_nonneg _))
    have h₂ : ‖H x (A u) v‖ ≤ G * (‖A‖ * √J) * √J := by
      apply ((H x).le_opNorm₂ (A u) v).trans
      gcongr
      exact hnorm j
    have h₃ : ‖H x (A x) Γ‖ ≤ G * ‖A‖ * (J*(3/2*D*√J*√J)) := by
      apply ((H x).le_opNorm₂ (A x) Γ).trans
      gcongr
    change |metricNabla0S g (metricDualOneForm g U) x (vec2 (I := I₄) u v)| ≤ L
    rw [linear_dual_component g A U hU x u v]
    exact (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add h₁ h₂)) h₃)
  have h := sqrt_normSq0S_le_card_of_component_bound g x 2 b
    (metricInverseInBasis_of_orthonormal g b hb) T L hL (fun s => ?_)
  · have hc : Fintype.card (Fin 2 → Fin (Module.finrank ℝ (TangentSpace I₄ x))) = 16 := by
      change Fintype.card (Fin 2 → Fin (Module.finrank ℝ Cart)) = 16
      norm_num [Fintype.card_fun,Cart,Euc]
    rwa [hc, Nat.cast_ofNat, show Real.sqrt (16 : ℝ) = 4 by norm_num] at h
  · rw [component0S_apply]
    have he : (fun k : Fin 2 => b (s k)) = vec2 (I := I₄) (b (s 0)) (b (s 1)) :=
      funext fun i => by fin_cases i <;> rfl
    rw [he]
    exact bound _ _

end BryantLaw
