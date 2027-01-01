/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckParameters.SmallAlignment
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.SecondTransition
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Rotation

/-! Original neighboring charts yield supported corrections in their native dyadic units. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "Id" => ContinuousLinearMap.id ℝ V
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

/-- A normalized change of shell unit consists of twice an orthogonal change and one
small smooth correction. Both descend to the actual quotient cylinders and compare the
actual original charts exactly on the designated middle band. -/
structure DyadicShellGauge (Q D : RoundSphereQuotient V 3)
    (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
    (e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞) (δ : ℝ) where
  orthogonal : V ≃ₗᵢ[ℝ] V
  lift : V ≃ₘ⟮𝓡 4, 𝓡 4⟯ V
  step : (positiveRadius × Q.Q) ≃ₘ⟮J, J⟯ (positiveRadius × D.Q)
  correction : (positiveRadius × Q.Q) ≃ₘ⟮J, J⟯ (positiveRadius × Q.Q)
  step_radius : ∀ z, (step z).1.val = 2 * z.1.val
  step_cover : ∀ x : V, x ≠ 0 → step (roundShellCover Q x) = roundShellCover D (2 • orthogonal x)
  correct_cover : ∀ x : V, x ≠ 0 → correction (roundShellCover Q x) = roundShellCover Q (lift x)
  origin : lift 0 = 0
  displacement : ∀ x, ‖lift x - x‖ ≤ δ
  derivative : ∀ x, ‖fderiv ℝ lift x - Id‖ ≤ δ
  hessian : ∀ x, ‖fderiv ℝ (fderiv ℝ lift) x‖ ≤ δ
  fixed : ∀ z, z.1.val < 1 / 2 → correction z = z
  agree : ∀ z, z.1.val ∈ Icc (21 / 32) (3 / 4) →
    step (correction z) ∈ e'.source ∧ e z = e' (step (correction z))

theorem exists_nonzero_cover_parameter (Q : RoundSphereQuotient V 3) (z : positiveRadius × Q.Q) :
    ∃ x : V, x ≠ 0 ∧ roundShellCover Q x = z := by
  obtain ⟨u,hu⟩ := Q.proj_surjective z.2
  refine ⟨z.1.val • u.val,smul_ne_zero z.1.property.ne' ?_,?_⟩
  · have hn : ‖(u : V)‖ = 1 := by simp
    exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  · rw [roundShellCover_smul_of_direction,hu]

theorem DyadicShellGauge.radial_displacement {Q D : RoundSphereQuotient V 3}
    {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}
    {e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞} {δ : ℝ}
    (H : DyadicShellGauge Q D e e' δ) (z : positiveRadius × Q.Q) :
    |(H.correction z).1.val - z.1.val| ≤ δ := by
  obtain ⟨x,hx,rfl⟩ := exists_nonzero_cover_parameter Q z
  have h : H.lift x ≠ 0 := fun he => hx (H.lift.injective (he.trans H.origin.symm))
  rw [H.correct_cover x hx,roundShellCover_radius Q x hx,roundShellCover_radius Q _ h]
  exact (abs_norm_sub_norm_le _ _).trans (H.displacement x)

private theorem exists_correction_tolerances (C δ : ℝ) (n : ℕ) (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ η > (0:ℝ), η ≤ 1 / 32 ∧ η ≤ δ ∧ C * η < 1 ∧ C * η ≤ δ / 2 ∧ 4 * η * n ≤ 9 / 16 := by
  let b := min (min δ 1) 1
  have hb : 0 < b := lt_min (lt_min hδ zero_lt_one) zero_lt_one
  have hbδ : b ≤ δ := (min_le_left ..).trans (min_le_left ..)
  have hb₁ : b ≤ 1 := min_le_right ..
  let d := 128*(C+(n:ℝ)+1)
  have hd : 0 < d := by dsimp [d]; positivity
  let η := b/d
  have hη : 0 < η := div_pos hb hd
  have he : η*d = b := div_mul_cancel₀ _ hd.ne'
  have hbig : (128:ℝ) ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc : 2*C ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn : 16*(n:ℝ) ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₁ := mul_le_mul_of_nonneg_left hbig hη.le
  have h₂ := mul_le_mul_of_nonneg_left hc hη.le
  have h₃ := mul_le_mul_of_nonneg_left hn hη.le
  refine ⟨η,hη,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- Actual independently selected shells in units s and s/2, with equal group orders,
produce an exact compatible change of units. Its Cartesian displacement, first derivative
error, and Hessian error are all at most the prescribed tolerance. -/
theorem exists_dyadic_shell_gauge (Q D : RoundSphereQuotient.{0, 0} V 3) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M]
      [IsManifold (𝓡 4) ∞ M] (g : SmoothRiemannianMetric (𝓡 4) M) (p : M) (s : ℝ) (hs : 0 < s)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
      (e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞),
      Nat.card Q.Γ = Nat.card D.Γ →
      IsMarkedC1RoundShellApproximation Q (scaleMetric (s⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr hs)) g) p (1/4) 3 ε e →
      IsMarkedC1RoundShellApproximation D (scaleMetric ((s/2)⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr (half_pos hs))) g) p (1/4) 3 ε e' →
      Nonempty (DyadicShellGauge Q D e e' δ) := by
  obtain ⟨C,hC,hcorr⟩ := exists_second_order_shell_transition (a := 9/16) (b := 21/32)
    (c := 3/4) (d := 7/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨η,hη,hη',hηδ,hCη,hCδ,hΓ⟩ := exists_correction_tolerances C δ (Nat.card D.Γ) hC hδ
  obtain ⟨ε,hε,hεδ,H⟩ := exists_small_dyadic_alignment Q D hη hη' (β := δ/216) (by positivity)
  refine ⟨ε,hε,by linarith,?_⟩
  intro M top ch sm g p s hs e e' hc he he'
  obtain ⟨A,F,h⟩ := H M g p s hs e e' he he'
  obtain ⟨_,B,_,hB,hBc⟩ := h.exists_rotation_descent hc
  obtain ⟨G,j,hm,hout,hj,hG,hD,hDD⟩ := hcorr M Q D e _ _ _ _ _ _ A F h hη.le (by positivity)
    (by linarith) hCη (by norm_num) (by norm_num) (fun _ hx => hx) hΓ
  let T := B.trans (roundShellDilation D 2 (by norm_num))
  have h₀ : G 0 = 0 := hout 0 (by norm_num)
  have hG₀ {x : V} (hx : x ≠ 0) : G x ≠ 0 := fun hh => hx (G.injective (hh.trans h₀.symm))
  have hR (z : positiveRadius × Q.Q) : (T z).1.val = 2*z.1.val := by
    change 2*(B z).1.val = _
    rw [hB]
  refine ⟨⟨A,G,T,j,hR,?_,hj,h₀,fun x => (hG x).trans hηδ,
    fun x => (hD x).trans (by linarith),fun x => (hDD x).trans (by linarith),?_,?_⟩⟩
  · intro x hx
    change roundShellDilation D 2 _ (B (roundShellCover Q x)) = _
    rw [hBc x hx,roundShellDilation_cover D (by norm_num) (by simpa using hx)]
    norm_cast
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := exists_nonzero_cover_parameter Q z
    rw [roundShellCover_radius Q x hx] at hz
    rw [hj x hx,hout x (fun hh => by linarith [hh.1])]
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := exists_nonzero_cover_parameter Q z
    rw [roundShellCover_radius Q x hx] at hz
    have hu : x ∈ openCartesianAnnulus (17/32) (29/32) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have hF : ‖G x‖ ∈ Icc (1/8) (3/2) := by
      have ht := (abs_norm_sub_norm_le (G x) x).trans (hG x)
      obtain ⟨h₁,h₂⟩ := abs_le.mp ht
      exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have hrad : (T (j (roundShellCover Q x))).1.val = 2*‖G x‖ := by
      rw [hR,hj x hx,roundShellCover_radius Q _ (hG₀ hx)]
    refine ⟨he'.source ⟨by rw [hrad]; linarith [hF.1],by rw [hrad]; linarith [hF.2]⟩,?_⟩
    change e (roundShellCover Q x) = e' (roundShellDilation D 2 _ (B (j (roundShellCover Q x))))
    rw [hj x hx,hBc _ (hG₀ hx),hm x hz,A.apply_symm_apply]
    exact (h.transition x hu).2.symm

end DifferentialGeometry.FourManifold
