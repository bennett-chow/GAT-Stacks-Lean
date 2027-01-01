/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ConnectionForm.RadialCoframe
import RicciFlow.Geometry.Curvature.Bounds.SectionalCoordinates

/-! # Radial orthonormal frames with an actual metric derivative bound

All public conclusions use the explicit metric `g`; no model tangent norm is
substituted for it. The metric-induced fiber norm is used only inside the proof.
Sectional pinching and an upper coordinate metric comparison produce the
Levi-Civita derivative bound for one and the same constructed radial frame.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian
open Connection Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Parallel extension of a prescribed initial orthonormal frame, with an actual
metric derivative estimate under sectional pinching and coordinate comparison.
The case `C = 2` gives the constant `18*K` in the derivative estimate. -/
theorem exists_radial_frame_of_sectional_coordinate_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e0 : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (0 : E))
    (he0 : ∀ v w, g.inner 0 (e0 v) (e0 w) = inner ℝ v w)
    {r K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hsec : ∀ p ∈ Metric.ball (0 : E) r,
      ∀ v w : TangentSpace 𝓘(ℝ, E) p, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g p v w| ≤ K)
    (hmetric : ∀ p ∈ Metric.ball (0 : E) r, ∀ X : E,
      g.inner p ((NormedSpace.fromTangentSpace p).symm X)
        ((NormedSpace.fromTangentSpace p).symm X) ≤ C * ‖X‖ ^ 2) :
    ∃ e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      e 0 = e0 ∧
      (∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E))) ∧
      (∀ x v w, g.inner x (e x v) (e x w) = inner ℝ v w) ∧
      (∀ x w t, (LeviCivita g).derivAlongWithin (fun s : ℝ => s • x)
        (fun s => e (s • x) w) univ t = 0) ∧
      ∀ x ∈ Metric.ball (0 : E) r, ∀ X w : E,
        let Z := (LeviCivita g) (fun y => e y w) x
          ((NormedSpace.fromTangentSpace x).symm X)
        Real.sqrt (g.inner x Z Z) ≤ 9 * C * K * ‖x‖ * ‖X‖ * ‖w‖ := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) := ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ x : E, NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      x
  let : ∀ x : E, NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := targetNorm
  let : ∀ x : E, SeminormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) :=
    fun x => (targetNorm x).toSeminormedAddCommGroup
  let : ∀ x : E, InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := fun x =>
    Bundle.instInnerProductSpaceReal x
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  let := LeviCivita_isContMDiff g
  have hmc : @CovariantDerivative.IsMetricCompatible E _ _ E _ 𝓘(ℝ, E) E _ _ E _ _
      (TangentSpace 𝓘(ℝ, E) : E → Type _) _ targetNorm _ _ (LeviCivita g) _ _ _ _ := by
    apply (CovariantDerivative.isMetricCompatible_iff _).mpr
    intro x X σ τ _ hσ hτ
    exact (LeviCivita_isMetricCompatible g).apply hσ hτ (X x)
  let e0i : E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) (0 : E) :=
    e0.toLinearEquiv.isometryOfInner he0
  obtain ⟨q, hq0, hq, hp, hrad⟩ := hmc.exists_smooth_radial_coframe
    (LeviCivita_isContMDiff g) e0i.symm
  have hnorm (p : E) (z : TangentSpace 𝓘(ℝ, E) p) :
      Real.sqrt (g.inner p z z) = ‖z‖ := by
    change Real.sqrt (inner ℝ z z) = ‖z‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  have hR (p : E) (hp : p ∈ Metric.ball (0 : E) r) (X Y : E)
      (z : TangentSpace 𝓘(ℝ, E) p) :
      ‖riemannOp (LeviCivita g) p ((NormedSpace.fromTangentSpace p).symm X)
        ((NormedSpace.fromTangentSpace p).symm Y) z‖ ≤ 18 * C * K * ‖X‖ * ‖Y‖ * ‖z‖ := by
    simpa only [hnorm] using Geometry.sqrt_inner_riemannOp_le_of_sectional_coordinate_bound
      g p hK hC (hsec p hp) (hmetric p hp) X Y z
  let e (x : E) : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x := (q x).symm.toContinuousLinearEquiv
  refine ⟨e, ?_, hq, ?_, hp, ?_⟩
  · change (q 0).symm.toContinuousLinearEquiv = e0
    rw [hq0]
    rfl
  · intro x v w
    exact (q x).symm.inner_map_map v w
  · intro x hx X w
    have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt
        (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
    have hb := @CovariantDerivative.norm_coframeCoefficients_le_of_radial_curvature
      E _ _ _ E _ _ _ (TangentSpace 𝓘(ℝ, E) : E → Type _) _ targetNorm _ _ _ _ _
      (LeviCivita g) _ q hq _
      Metric.isOpen_ball (fun y _ => hrad y) _ (by positivity : 0 ≤ 18 * C * K) hR x hseg
    have hd := @CovariantDerivative.coframeCoefficients_covariantDerivative
      E _ _ E _ _ _ (TangentSpace 𝓘(ℝ, E) : E → Type _) _ targetNorm _ _ _ _
      (LeviCivita g) q x
      (fun u => (hq u x).of_le (by simp)) _
      ((hq w x).mdifferentiableAt (by simp)) X
    simp only [LinearIsometryEquiv.apply_symm_apply, connectionFormCovDeriv,
      fderiv_const_apply, zero_apply, zero_add] at hd
    dsimp only
    rw [hnorm, ← (q x).norm_map]
    change ‖q x ((LeviCivita g) (fun y => (q y).symm w) x
      ((NormedSpace.fromTangentSpace x).symm X))‖ ≤ _
    rw [← hd]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg w))).trans
      (by nlinarith only [(mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (norm_nonneg X)) (norm_nonneg w))])

end DifferentialGeometry.Geometry.Riemannian
