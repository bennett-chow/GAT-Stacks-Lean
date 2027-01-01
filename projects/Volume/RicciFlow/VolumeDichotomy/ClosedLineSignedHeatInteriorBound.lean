/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineCoordinateSquareBound
import RicciFlow.Analysis.Parabolic.LocalCylinder.BernsteinGradient
import RicciFlow.Analysis.Parabolic.LocalCylinder.TimeRestriction

/-! # Interior supremum control for signed heat coordinates

Restrict the actual coordinate heat equation to smaller cylinders and
apply the local Bernstein estimate. Squaring the signed coordinate then
allows its true second moment to control its supremum.
-/
noncomputable section
open Set Metric MeasureTheory RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [ProperSpace E] [Fintype ι]
  [MeasurableSpace E] [BorelSpace E]

/-- Interior bounds for both signs of a heat coordinate, uniform for
coefficients with common ellipticity and derivative bounds. -/
theorem closedLine_signed_coordinate_bound_of_parabolic_equation
    (μ : Measure E) [μ.IsAddHaarMeasure] (hn : 0 < Module.finrank ℝ E)
    {a b R ell K m₀ M₀ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hab : a < b)
    (hell : 0 < ell) (hK : 0 ≤ K) (hm₀ : 0 < m₀) (hM₀ : 0 ≤ M₀)
    (x₀ : E) {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ R ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (u ρ : ℝ → E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (hAdiff : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ i j,
      DifferentiableAt ℝ (fun y => A t y i j) x)
    (hBdiff : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, DifferentiableAt ℝ (drift t) x)
    (hAsymm : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, (A t x).IsHermitian)
    (helliptic : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A t x i j * z i * z j)
    (hA : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ i j, |A t x i j| ≤ K)
    (hB : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ‖drift t x‖ ≤ K)
    (hDA : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ i j,
      ‖fderiv ℝ (fun y => A t y i j) x‖ ≤ K)
    (hDB : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ‖fderiv ℝ (drift t) x‖ ≤ K)
    (heq : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
      cylinderOperator a b e A drift u t x = 0)
    (hρ : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, m₀ ≤ ρ t x)
    (hmass : ∀ t ∈ Icc a b,
      ∫⁻ x in ball x₀ R, ENNReal.ofReal (u t x ^ 2 * ρ t x) ∂μ ≤ ENNReal.ofReal M₀) :
    let C := bernsteinGradientConstant (Fintype.card ι) ell K
    ∀ δ > 0, ∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ R, δ ≤ parabolicDepth x₀ R a t x →
      |u t x| ≤ Real.sqrt (sliceMassCoefficient μ (2 * C) m₀ * M₀ * δ⁻¹ ^ Module.finrank ℝ E) := by
  intro C δ hδ
  have hC : 1 ≤ C := bernsteinGradientConstant_ge_one (Fintype.card ι) hell hK
  have hdiff (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ ball x₀ R) :
      DifferentiableAt ℝ (u t) x :=
    ((hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)).contDiffAt
        (hU.mem_nhds (hball (ball_subset_closedBall hx)))).differentiableAt (by simp)
  have hg (x : E) (t r M : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
      (ha : a ≤ t - r ^ 2) (hb : t ≤ b) (hsub : closedBall x r ⊆ ball x₀ R)
      (hM : 0 ≤ M)
      (hbound : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ closedBall x r, |u s y| ≤ M) :
      ∀ y ∈ closedBall x (r / 2), r * ‖fderiv ℝ (u t) y‖ ≤ C * M := by
    have htime : Icc (t - r ^ 2) t ⊆ Icc a b :=
      fun s hs => ⟨ha.trans hs.1, hs.2.trans hb⟩
    have hsmall : ball x r ⊆ ball x₀ R := ball_subset_closedBall.trans hsub
    have hclosed : closedBall x r ⊆ U := hsub.trans (ball_subset_closedBall.trans hball)
    have hu' : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc (t - r ^ 2) t ×ˢ U) :=
      hu.mono (prod_mono htime Subset.rfl)
    have heq' (s : ℝ) (hs : s ∈ Icc (t - r ^ 2) t) (y : E) (hy : y ∈ ball x r) :
        cylinderOperator (t - r ^ 2) t e A drift u s y = 0 := by
      have hut : DifferentiableWithinAt ℝ (fun v => u v y) (Icc a b) s :=
        (hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun v hv => ⟨hv, hclosed (ball_subset_closedBall hy)⟩)).differentiableOn
            (by simp) s (htime hs)
      rw [cylinderOperator_time_restrict (by nlinarith [sq_pos_of_pos hr]) htime hs
        e A drift u y hut]
      exact heq s (htime hs) y (hsmall hy)
    have h := coordinate_bernstein_gradient_bound hr hr1 (by ring) hell hK hM x hU hclosed
      e A drift (fun _ _ => 0) u hu'
      (fun s hs y hy => hAdiff s (htime hs) y (hsmall hy))
      (fun s hs y hy => hBdiff s (htime hs) y (hsmall hy))
      (fun _ _ _ _ => differentiableAt_const _)
      (fun s hs y hy => hAsymm s (htime hs) y (hsmall hy))
      (fun s hs y hy => helliptic s (htime hs) y (hsmall hy))
      (fun s hs y hy => hA s (htime hs) y (hsmall hy))
      (fun s hs y hy => hB s (htime hs) y (hsmall hy))
      (fun s hs y hy => hDA s (htime hs) y (hsmall hy))
      (fun s hs y hy => hDB s (htime hs) y (hsmall hy))
      (fun _ _ _ _ => by simpa using hK)
      (fun _ _ _ _ => hK) (fun s hs y hy => by simpa using heq' s hs y hy) hbound
    exact h t ⟨by nlinarith [sq_nonneg (r / 2)], le_rfl⟩
  exact closedLine_coordinate_abs_bound_from_second_moment μ hn hR hR1 hab hC hm₀ hM₀ x₀ u ρ
    (hu.continuousOn.mono (prod_mono Subset.rfl hball)) hdiff hρ hmass hg hδ

end RicciFlow.VolumeDichotomy
