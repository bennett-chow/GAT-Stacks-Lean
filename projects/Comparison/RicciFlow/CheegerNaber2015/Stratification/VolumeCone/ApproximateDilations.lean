/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.QuadraticDilation
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.TestPointVariation

/-! Approximate squared-distance dilations in either radial direction. -/

noncomputable section
open Set Filter
namespace Metric

/-- Residual in the quadratic cone identity with original endpoint x,
dilated endpoint w, and arbitrary test point y. -/
def radialDilationError {X : Type*} [PseudoMetricSpace X] (o : X) (c : ℝ) (x w y : X) : ℝ :=
  dist y w ^ 2 - (c * dist y x ^ 2 + (c ^ 2 - c) * dist o x ^ 2 + (1 - c) * dist o y ^ 2)

/-- All dilation factors are realized with arbitrarily small uniform errors on fixed balls;
the original endpoint lies arbitrarily near any prescribed point. -/
def HasApproximateDilations {M : ℕ → Type*} [∀ i, PseudoMetricSpace (M i)] (o : ∀ i, M i) : Prop :=
  ∀ c > (0 : ℝ), ∀ R > 0, ∀ ε > 0, ∀ᶠ i in atTop, ∀ z ∈ ball (o i) R,
    ∃ x w : M i, dist x z < ε ∧ dist (o i) w = c * dist (o i) x ∧
      ∀ y ∈ ball (o i) R, |radialDilationError (o i) c x w y| ≤ ε

theorem HasApproximateDilations.comp {M : ℕ → Type*} [∀ i, PseudoMetricSpace (M i)]
    {o : ∀ i, M i} (h : HasApproximateDilations o) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    HasApproximateDilations (fun i => o (φ i)) :=
  fun c hc R hR ε hε => hφ.eventually (h c hc R hR ε hε)

/-- Swapping a radial pair reciprocates its factor and multiplies the residual by its
negative reciprocal. The exact radial distance is the only geometric input. -/
theorem radialDilationError_inv {X : Type*} [PseudoMetricSpace X] (o : X) {a : ℝ} (ha : a ≠ 0)
    (x w y : X) (hr : dist o w = a * dist o x) :
    radialDilationError o a⁻¹ w x y = -a⁻¹ * radialDilationError o a x w y := by
  simp only [radialDilationError, hr]
  field_simp
  ring

/-- Inward witnesses close to either prescribed endpoint give approximate dilations for
every positive factor. -/
theorem hasApproximateDilations_of_forward_reverse {M : ℕ → Type*}
    [∀ i, PseudoMetricSpace (M i)] (o : ∀ i, M i) (P : ∀ i, ℝ → M i → M i)
    (hr : ∀ i a, a ∈ Ioc (0 : ℝ) 1 → ∀ x, dist (o i) (P i a x) = a * dist (o i) x)
    (hpair : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ R > 0, ∀ τ > 0, ∀ᶠ i in atTop, ∀ z ∈ ball (o i) (a * R),
      let good := fun x : M i => ∀ y ∈ ball (o i) R,
        |DifferentialGeometry.quadraticContractionError dist (o i) a (P i a) y x| ≤ τ
      (∃ x, dist x z < τ ∧ good x) ∧ (∃ x, dist (P i a x) z < τ ∧ good x)) :
    HasApproximateDilations o := by
  intro c hc R hR ε hε
  by_cases hc₁ : c ≤ 1
  · have ha : c ∈ Ioc (0 : ℝ) 1 := ⟨hc, hc₁⟩
    filter_upwards [hpair c ha (R / c) (div_pos hR hc) ε hε] with i hi
    intro z hz
    obtain ⟨x, hx, hg⟩ := (hi z (by rwa [mul_div_cancel₀ _ hc.ne'])).1
    refine ⟨x, P i c x, hx, hr i c ha x, fun y hy => hg y (ball_subset_ball ?_ hy)⟩
    exact (le_div_iff₀ hc).mpr (mul_le_of_le_one_right hR.le hc₁)
  · let a := c⁻¹
    have ha : a ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hc, (inv_le_one₀ hc).mpr (by linarith)⟩
    have hac : a⁻¹ = c := inv_inv _
    have hεa : ε * a ≤ ε := mul_le_of_le_one_right hε.le ha.2
    filter_upwards [hpair a ha (R / a) (div_pos hR ha.1) (ε * a) (mul_pos hε ha.1)] with i hi
    intro z hz
    obtain ⟨x, hx, hg⟩ := (hi z (by rwa [mul_div_cancel₀ _ ha.1.ne'])).2
    have hrad := hr i a ha x
    refine ⟨P i a x, x, hx.trans_le hεa, ?_, ?_⟩
    · rw [hrad, ← hac, inv_mul_cancel_left₀ ha.1.ne']
    · intro y hy
      have h := hg y (ball_subset_ball ((le_div_iff₀ ha.1).mpr
        (mul_le_of_le_one_right hR.le ha.2)) hy)
      rw [← hac, radialDilationError_inv _ ha.1.ne' _ _ _ hrad, abs_mul, abs_neg,
        abs_of_pos (inv_pos.mpr ha.1)]
      exact (mul_le_mul_of_nonneg_left h (inv_pos.mpr ha.1).le).trans_eq (by
        field_simp [ha.1.ne'])

end Metric
