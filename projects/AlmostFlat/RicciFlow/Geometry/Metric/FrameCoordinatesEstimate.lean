/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.FrameCoordinates
import RicciFlow.Geometry.Connection.ConnectionForm.CoframeTorsion
import RicciFlow.Analysis.Calculus.RadialOneForm
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-! # Coordinate control from an actual radial frame derivative bound

The first structure equation of the actual torsion-free Levi-Civita connection
and the radial homotopy formula control the inverse frame in fixed coordinates.
All metric bounds refer to the explicit metric, including the fiber norm.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian
open Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- A normalized coframe with linearly controlled actual Levi-Civita derivative
differs quadratically from ordinary coordinates. -/
theorem norm_frame_inverse_coordinates_sub_id_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ y : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) y)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun y => (⟨y, e y w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ y v w, g.inner y (e y v) (e y w) = inner ℝ v w)
    {U : Set E} (hU : IsOpen U)
    (hrad : ∀ y ∈ U, (e y).symm ((NormedSpace.fromTangentSpace y).symm y) = y)
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hupper : ∀ y ∈ U, ∀ v : E, g.inner y v v ≤ L ^ 2 * ‖v‖ ^ 2)
    (hframe : ∀ y ∈ U, ∀ X w : E,
      let Z := (LeviCivita g) (fun z => e z w) y
        ((NormedSpace.fromTangentSpace y).symm X)
      Real.sqrt (g.inner y Z Z) ≤ C * ‖y‖ * ‖X‖ * ‖w‖)
    (x : E) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) :
    ‖(e x).symm.toContinuousLinearMap.comp
      (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ ≤ (2 * C * L / 3) * ‖x‖ ^ 2 := by
  let θ : E → E →L[ℝ] E := fun y => (e y).symm.toContinuousLinearMap.comp
    (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap
  have hθ : ContDiff ℝ ∞ θ := contDiff_frame_inverse_coordinates e he
  have hθbound (y : E) (hy : y ∈ U) (v : E) : ‖θ y v‖ ≤ L * ‖v‖ := by
    have hsq : ‖θ y v‖ ^ 2 = g.inner y v v := by
      have hh := ho y (θ y v) (θ y v)
      have hev : e y (θ y v) = (NormedSpace.fromTangentSpace y).symm v :=
        (e y).apply_symm_apply _
      rw [hev, real_inner_self_eq_norm_sq] at hh
      exact hh.symm
    have hu := hupper y hy v
    nlinarith [norm_nonneg (θ y v), norm_nonneg v, mul_nonneg hL (norm_nonneg v)]
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ y : E, NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) y) := fun y =>
    instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let : ∀ y : E, NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) y) := targetNorm
  let : ∀ y : E, SeminormedAddCommGroup (TangentSpace 𝓘(ℝ, E) y) :=
    fun y => (targetNorm y).toSeminormedAddCommGroup
  let : ∀ y : E, InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) y) := fun y =>
    Bundle.instInnerProductSpaceReal y
  let ei (y : E) : E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) y :=
    (e y).toLinearEquiv.isometryOfInner (ho y)
  let q (y : E) := (ei y).symm
  have hq (y : E) (w : E) : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 1
      (fun z => (⟨z, (q z).symm w⟩ : TangentBundle 𝓘(ℝ, E) E)) y :=
    (he w y).of_le (by simp)
  let A := @CovariantDerivative.coframeCoefficients E _ _ E _ _ _
    (TangentSpace 𝓘(ℝ, E) : E → Type _) _ targetNorm _ _ _ _ (LeviCivita g) q
  have hAnorm (y : E) (hy : y ∈ U) : ‖A y‖ ≤ C * ‖y‖ := by
    apply @CovariantDerivative.norm_coframeCoefficients_le_of_covariantDerivative_bound
      E _ _ E _ _ _ (TangentSpace 𝓘(ℝ, E) : E → Type _) _ targetNorm _ _ _ _
      (LeviCivita g) q y (hq y) (C * ‖y‖) (mul_nonneg hC (norm_nonneg y))
    intro X w
    have hn (z : TangentSpace 𝓘(ℝ, E) y) :
        @norm _ (targetNorm y).toNorm z = Real.sqrt (g.inner y z z) := by
      change ‖z‖ = Real.sqrt (inner ℝ z z)
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
    rw [hn]
    exact hframe y hy X w
  have hstructure (y X Y : E) :
      fderiv ℝ θ y X Y - fderiv ℝ θ y Y X =
        -A y X (θ y Y) + A y Y (θ y X) := by
    have hh := (LeviCivita g).coframeCoefficients_torsion q (hq y) X Y
    dsimp only at hh
    rw [LeviCivita_torsion_eq_zero, Pi.zero_apply, zero_apply, zero_apply, map_zero,
      zero_sub] at hh
    have happly (v w : E) : fderiv ℝ (fun z => θ z v) y w = fderiv ℝ θ y w v := by
      have hd := ((hθ.differentiable (by simp) y).hasFDerivAt.clm_apply
        (hasFDerivAt_const v y)).fderiv
      simpa only [ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply] using
        congrArg (fun B : E →L[ℝ] E => B w) hd
    change fderiv ℝ (fun z => θ z Y) y X - fderiv ℝ (fun z => θ z X) y Y =
      -A y X (θ y Y) + A y Y (θ y X) at hh
    rwa [happly, happly] at hh
  apply ContinuousLinearMap.norm_sub_id_le_of_radial_fderiv_sub_bound hU
    (hθ.of_le (by simp)).contDiffOn hrad (show 0 ≤ 2 * C * L by positivity) _ x hseg
  intro y hy X Y
  rw [hstructure]
  have hb (v w : E) : ‖A y v (θ y w)‖ ≤ C * ‖y‖ * ‖v‖ * (L * ‖w‖) := by
    apply ((A y v).le_opNorm (θ y w)).trans
    apply mul_le_mul
    · exact ((A y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hAnorm y hy) (norm_nonneg v))
    · exact hθbound y hy w
    · exact norm_nonneg _
    · positivity
  calc
    ‖-A y X (θ y Y) + A y Y (θ y X)‖ ≤ ‖A y X (θ y Y)‖ + ‖A y Y (θ y X)‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_neg])
    _ ≤ C * ‖y‖ * ‖X‖ * (L * ‖Y‖) + C * ‖y‖ * ‖Y‖ * (L * ‖X‖) :=
      add_le_add (hb X Y) (hb Y X)
    _ = (2 * C * L) * ‖y‖ * ‖X‖ * ‖Y‖ := by ring

end DifferentialGeometry.Geometry.Riemannian
