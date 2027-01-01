/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.CoordinateGroupODE
import RicciFlow.Geometry.LieGroup.SmoothGroupExtension
import RicciFlow.Geometry.LieGroup.RadialVariation

/-! # A common actual radial ODE tube for bounded smooth forms

The radius is chosen before the coefficient form. Smooth representatives are
extended and normalized using actual global coordinates, agreeing with the
original radial solution on a neighborhood of a fixed smaller compact tube.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set Metric Filter
open scoped Manifold ContDiff Topology
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Bounded smooth coefficient forms have actual globally smooth radial solution
representatives on one common tube containing [0,1] times a fixed domain ball.
The radius precedes the form and no derivative bounds on the form are input. -/
theorem exists_uniform_radial_group_ode
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (hc : c 0 = 1)
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) :
    ∃ r > 0, 2 * r ≤ R ∧ ∀ (omega : P → P →L[ℝ] E), ContDiff ℝ ∞ omega →
      (∀ y ∈ ball (0 : P) R, ‖omega y‖ ≤ M) →
      ∃ γ : ℝ × P → G, ContMDiff 𝓘(ℝ, ℝ × P) I ∞ γ ∧
        (∀ x, γ (0, x) = 1) ∧
        (∀ x ∈ ball (0 : P) r, ∀ t ∈ Ioo (-(3 / 2 : ℝ)) (3 / 2),
          HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ (s, x)) t
            ((1 : ℝ →L[ℝ] ℝ).smulRight
              (mulInvariantVectorField (I := I)
                (show GroupLieAlgebra I G from radialVelocity omega (t, x)) (γ (t, x))))) ∧
        (∀ x ∈ ball (0 : P) r, ∀ t ∈ Icc (-(3 / 2 : ℝ)) (3 / 2),
          c.symm (γ (t, x)) ∈ closedBall (0 : Q) 1) := by
  obtain ⟨δ, hδ, hsolve⟩ := exists_uniform_group_ode_velocity_threshold
    (P := P) c (0 : Q)
  let r := min (R / 4) (δ / (2 * (M + 1)))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : 4 * r ≤ R := by
    have h := min_le_left (R / 4) (δ / (2 * (M + 1)))
    dsimp [r]
    linarith
  have hrδ : 2 * (M + 1) * r ≤ δ := by
    have h := (le_div_iff₀ (show 0 < 2 * (M + 1) by positivity)).mp
      (min_le_right (R / 4) (δ / (2 * (M + 1))))
    dsimp [r]
    nlinarith [h]
  refine ⟨r, hr, by linarith, ?_⟩
  intro omega homega hbound
  have hb (x : P) (hx : x ∈ ball (0 : P) (2 * r)) (t : ℝ)
      (ht : t ∈ Icc (-2 : ℝ) 2) : ‖radialVelocity omega (t, x)‖ ≤ δ := by
    have hxnorm : ‖x‖ < 2 * r := by simpa only [mem_ball, dist_zero_right] using hx
    have htx : t • x ∈ ball (0 : P) R := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      calc |t| * ‖x‖ ≤ 2 * ‖x‖ := mul_le_mul_of_nonneg_right (abs_le.mpr ht) (norm_nonneg x)
        _ < 4 * r := by linarith
        _ ≤ R := hrR
    calc ‖radialVelocity omega (t, x)‖ ≤ ‖omega (t • x)‖ * ‖x‖ :=
        (omega (t • x)).le_opNorm x
      _ ≤ M * (2 * r) := mul_le_mul (hbound _ htx) hxnorm.le (norm_nonneg x) hM
      _ ≤ δ := by nlinarith
  obtain ⟨f, hf, hfzero, hfode, hfstate⟩ := hsolve (radialVelocity omega)
    (contDiff_radialVelocity omega homega) (ball (0 : P) (2 * r)) isOpen_ball hb
  let K : Set (ℝ × P) := Icc (-(3 / 2 : ℝ)) (3 / 2) ×ˢ closedBall (0 : P) r
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKU : K ⊆ Ioo (-2 : ℝ) 2 ×ˢ ball (0 : P) (2 * r) := by
    intro q hq
    refine ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ?_⟩
    exact closedBall_subset_ball (by linarith) hq.2
  have hz : ∀ x ∈ ball (0 : P) (2 * r), f (0, x) = 1 := by
    intro x hx
    rw [hfzero x hx, hc]
  obtain ⟨γ, hγ, hγzero, heq⟩ := exists_global_smooth_normalized_extension c f
    (isOpen_Ioo.prod isOpen_ball) hK hKU hf
    (fun q hq => ⟨⟨by norm_num, by norm_num⟩, hq.2⟩)
    isOpen_ball (fun q hq => (hKU hq).2) hz
  refine ⟨γ, hγ, hγzero, ?_, ?_⟩
  · intro x hx t ht
    have htx : (t, x) ∈ K := ⟨Ioo_subset_Icc_self ht, ball_subset_closedBall hx⟩
    have hecurve : (fun s : ℝ => γ (s, x)) =ᶠ[𝓝 t] (fun s => f (s, x)) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (eventually_nhdsSet_iff_forall.mp heq (t, x) htx)
    have hd := (hfode x (hKU htx).2 t (hKU htx).1).congr_of_eventuallyEq_abuse hecurve
    have hepoint : γ (t, x) = f (t, x) := hecurve.self_of_nhds
    apply hd.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    change ℝ at a
    change a • (show E from mulInvariantVectorField (I := I)
      (show GroupLieAlgebra I G from radialVelocity omega (t, x)) (f (t, x))) =
        a • (show E from mulInvariantVectorField (I := I)
          (show GroupLieAlgebra I G from radialVelocity omega (t, x)) (γ (t, x)))
    exact congrArg (fun y : G => a • (show E from mulInvariantVectorField (I := I)
      (show GroupLieAlgebra I G from radialVelocity omega (t, x)) y)) hepoint.symm
  · intro x hx t ht
    have htx : (t, x) ∈ K := ⟨ht, ball_subset_closedBall hx⟩
    rw [heq.self_of_nhdsSet htx]
    exact hfstate x (hKU htx).2 t

end LieGroup
