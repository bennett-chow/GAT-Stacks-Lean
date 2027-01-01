/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.DepthMaximum
import RicciFlow.Analysis.Parabolic.LocalCylinder.BallMass

/-! # Actual slice mass controls a depth-weighted maximum

The local gradient input is explicit in this intermediate theorem. The scalar
PDE consumer discharges it using the checked coordinate Bernstein theorem.
-/
set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory
namespace RicciFlow.Analysis.Parabolic.LocalCylinder

/-- The fixed fraction of central depth used by the slice-mass argument. -/
def sliceMassFraction (n : ℕ) (C₁ : ℝ) : ℝ := 1 / (8 * C₁ * 2 ^ n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The original dimension-normalized mass constant for the actual measure. -/
def sliceMassCoefficient (μ : Measure E) (C₁ m₀ : ℝ) : ℝ :=
  2 / (m₀ * unitBallVolume μ * sliceMassFraction (Module.finrank ℝ E) C₁ ^ Module.finrank ℝ E)

/-- The complete depth-maximum argument from actual local gradient estimates
and actual slice masses. The compactness, spatial lower bound and ball-volume
normalization are proved here, rather than included in the gradient input. -/
theorem depth_weighted_bound_of_local_gradient
    (μ : Measure E) [μ.IsAddHaarMeasure] (hn : 0 < Module.finrank ℝ E)
    {R a b C₁ m₀ M₀ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hab : a < b)
    (hC₁ : 1 ≤ C₁) (hm₀ : 0 < m₀) (hM₀ : 0 ≤ M₀)
    (x₀ : E) (u ρ : ℝ → E → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ closedBall x₀ R))
    (hu0 : ∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ R, 0 ≤ u t x)
    (hud : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, DifferentiableAt ℝ (u t) x)
    (hρ : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, m₀ ≤ ρ t x)
    (hmass : ∀ t ∈ Icc a b,
      ∫⁻ x in ball x₀ R, ENNReal.ofReal (u t x * ρ t x) ∂μ ≤ ENNReal.ofReal M₀)
    (hgrad : ∀ (x : E) (t r M : ℝ), 0 < r → r ≤ 1 → a ≤ t - r ^ 2 → t ≤ b →
      closedBall x r ⊆ ball x₀ R → 0 ≤ M →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ closedBall x r, |u s y| ≤ M) →
      ∀ y ∈ closedBall x (r / 2), r * ‖fderiv ℝ (u t) y‖ ≤ C₁ * M) :
    ∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ R,
      parabolicDepth x₀ R a t x ^ Module.finrank ℝ E * u t x ≤
        sliceMassCoefficient μ C₁ m₀ * M₀ := by
  let n := Module.finrank ℝ E
  let γ := sliceMassFraction n C₁
  let Q := Icc a b ×ˢ closedBall x₀ R
  let F : ℝ × E → ℝ := fun p => parabolicDepth x₀ R a p.1 p.2 ^ n * u p.1 p.2
  have hCpos : 0 < C₁ := lt_of_lt_of_le (by norm_num) hC₁
  have hγ : 0 < γ := by dsimp [γ, sliceMassFraction]; positivity
  have hγ8 : γ ≤ 1 / 8 := by
    have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    dsimp [γ, sliceMassFraction]
    apply (div_le_div_iff₀ (by positivity : 0 < 8 * C₁ * 2 ^ n) (by norm_num)).2
    nlinarith [mul_le_mul hC₁ hp (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ C₁)]
  have hω := unitBallVolume_pos μ
  have hden : 0 < m₀ * unitBallVolume μ * γ ^ n := by positivity
  have hconstant : 0 ≤ sliceMassCoefficient μ C₁ m₀ * M₀ := by
    dsimp [sliceMassCoefficient]
    exact mul_nonneg (div_nonneg (by norm_num) hden.le) hM₀
  have hcompact : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall x₀ R)
  have hne : Q.Nonempty := ⟨(a, x₀), ⟨⟨le_rfl, hab.le⟩, mem_closedBall_self hR.le⟩⟩
  have hF : ContinuousOn F Q := ((continuous_parabolicDepth x₀ R a).pow n).continuousOn.mul hu
  obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn hne hF
  have hfinal : F p ≤ sliceMassCoefficient μ C₁ m₀ * M₀ := by
    by_cases hpositive : 0 < F p
    · let t := p.1
      let x := p.2
      let d := parabolicDepth x₀ R a t x
      have ht : t ∈ Icc a b := hp.1
      have hx : x ∈ closedBall x₀ R := hp.2
      have hd0 : 0 ≤ d := (parabolicDepth_bounds x₀ R a t hx).1
      have hdR : d ≤ R := (parabolicDepth_bounds x₀ R a t hx).2
      have hd : 0 < d := by
        by_contra h
        have he : d = 0 := le_antisymm (le_of_not_gt h) hd0
        change 0 < d ^ n * u t x at hpositive
        simp [he, ne_of_gt hn, n] at hpositive
      have hup : 0 < u t x := by
        change 0 < d ^ n * u t x at hpositive
        exact (mul_pos_iff_of_pos_left (pow_pos hd n)).1 hpositive
      have hmax' (s : ℝ) (hs : s ∈ Icc a b) (y : E) (hy : y ∈ closedBall x₀ R) :
          parabolicDepth x₀ R a s y ^ n * u s y ≤ d ^ n * u t x :=
        hmax (show (s, y) ∈ Q from ⟨hs, hy⟩)
      let r := d / 4
      have hr : 0 < r := by dsimp [r]; positivity
      have hr1 : r ≤ 1 := by dsimp [r]; linarith
      have htlocal : t ∈ Icc (t - r ^ 2) t := ⟨by nlinarith [sq_nonneg r], le_rfl⟩
      have hsub : closedBall x r ⊆ ball x₀ R := by
        intro y hy
        exact (parabolicDepth_comparison_cylinder ht hd htlocal hy).2.1
      have htime : a ≤ t - r ^ 2 := by
        have h := parabolicDepth_comparison_cylinder ht hd
          (show t - r ^ 2 ∈ Icc (t - r ^ 2) t from ⟨le_rfl, by nlinarith [sq_nonneg r]⟩)
          (mem_closedBall_self hr.le)
        exact h.1.1.le
      have hlocal (s : ℝ) (hs : s ∈ Icc (t - r ^ 2) t)
          (y : E) (hy : y ∈ closedBall x r) : |u s y| ≤ 2 ^ n * u t x := by
        have hinside := parabolicDepth_comparison_cylinder ht hd hs hy
        rw [abs_of_nonneg (hu0 s ⟨hinside.1.1.le, hinside.1.2⟩ y
          (ball_subset_closedBall hinside.2.1))]
        exact depth_maximum_comparison_bound n u ht hd hu0 hmax' hs hy
      have hg := hgrad x t r (2 ^ n * u t x) hr hr1 htime ht.2 hsub
        (by positivity) hlocal
      let L := 4 * C₁ * 2 ^ n * u t x / d
      have hL : 0 ≤ L := by dsimp [L]; positivity
      have hδr : γ * d ≤ r / 2 := by dsimp [r]; nlinarith [mul_le_mul_of_nonneg_right hγ8 hd.le]
      have hgrad' (y : E) (hy : y ∈ ball x (r / 2)) : ‖fderiv ℝ (u t) y‖ ≤ L := by
        have h := hg y (ball_subset_closedBall hy)
        apply (le_div_iff₀ hd).2
        dsimp [r] at h
        nlinarith
      have hscale : L * (γ * d) ≤ u t x / 2 := by
        have he : L * (γ * d) = u t x / 2 := by
          dsimp [L, γ, sliceMassFraction]
          field_simp
          ring
        exact he.le
      have hlower (y : E) (hy : y ∈ ball x (γ * d)) : u t x / 2 ≤ u t y := by
        apply half_value_on_ball_of_gradient_bound (show 0 < r / 2 by positivity)
          hδr hL ?_ hgrad' hscale hy
        intro z hz
        exact hud t ht z (hsub (closedBall_subset_closedBall
          (show r / 2 ≤ r by linarith) (ball_subset_closedBall hz)))
      have hsmall : ball x (γ * d) ⊆ ball x₀ R :=
        (ball_subset_ball (hδr.trans (by linarith : r / 2 ≤ r))).trans
          (ball_subset_closedBall.trans hsub)
      have hm := weighted_ball_mass_lower_bound μ (u t) (ρ t)
        (show 0 < γ * d by positivity) (show 0 ≤ u t x / 2 by positivity) hm₀.le hM₀
        hsmall hlower (fun y hy => hρ t ht y (hsmall hy)) (hmass t ht)
      change d ^ n * u t x ≤ (2 / (m₀ * unitBallVolume μ * γ ^ n)) * M₀
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hden).2
      rw [mul_pow] at hm
      dsimp only [n] at *
      nlinarith only [hm]
    · exact (le_of_not_gt hpositive).trans hconstant
  intro t ht x hx
  exact (hmax (show (t, x) ∈ Q from ⟨ht, hx⟩)).trans hfinal

/-- A depth-weighted upper bound gives the uniform bound on every region
with a fixed positive depth margin. -/
theorem bound_on_positive_depth_region
    {n : ℕ} {δ d u A : ℝ} (hδ : 0 < δ) (hd : δ ≤ d) (hu : 0 ≤ u)
    (hweighted : d ^ n * u ≤ A) : u ≤ A * δ⁻¹ ^ n := by
  have hp := pow_le_pow_left₀ hδ.le hd n
  have hm := (mul_le_mul_of_nonneg_right hp hu).trans hweighted
  have h := (le_div_iff₀ (pow_pos hδ n)).2 (by simpa [mul_comm] using hm)
  simpa [div_eq_mul_inv, inv_pow] using h

end RicciFlow.Analysis.Parabolic.LocalCylinder
