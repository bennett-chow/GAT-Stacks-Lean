/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.ComparisonOscillation

/-! # Uniform constants for the derivatives of a fixed harmonic comparison sequence -/

noncomputable section
open Set Manifold Filter Metric
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius Geometry.Riemannian Geometry.Riemannian.BonnetMyers
universe u
variable {n : ℕ}
local notation "Xn" => Coordinates n

theorem exists_comparison_jet_bounds (hn : 0 < n) (m : ℝ) {L R : ℝ} (hL : 0 ≤ L)
    (hR : 0 < R) (hR' : R ≤ 1) {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/4 ∧ L*t ≤ 1/4 ∧ ∃ K : ℝ≥0,
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace Xn M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (_ : RiemannianMetricComplete g) {o : M} {φ : OpenPartialHomeomorph Xn M},
      IsEllipticChart g m L o 1 φ → RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) →
      ∀ a : Xn, ‖a‖ ≤ 1 / 2 → ∀ (f : M → ℝ) (h : ComparisonSequence g (φ a) f R),
      (∀ z ∈ closedBall a (t*R), ‖fderiv ℝ (fderiv ℝ (h.scalar 0 ∘ φ)) z‖ ≤ K) ∧
      (∀ i : ℕ, ∀ z ∈ closedBall a (t * comparisonRadius R (i+1)),
        let v := (fun w => h.scalar (i+1) w - h.scalar i w) ∘ φ
        ‖fderiv ℝ (fderiv ℝ v) z - fderiv ℝ (fderiv ℝ v) a‖ ≤
          K * (‖z-a‖ / comparisonRadius R (i+1)) ^ (α:ℝ)) := by
  let : NeZero (Module.finrank ℝ Xn) := ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
  let A := smoothReplacementFactor n
  let V := R⁻¹^2 + 5*A
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (barrierFactor_pos n).le
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  obtain ⟨t₀,ht₀,ht₀',K,H⟩ := exists_nested_harmonic_hessian_control.{u} (n := n) m hL hV hα hα'
  let t := min t₀ (1/(4*(1+L)))
  have ht : 0 < t := lt_min ht₀ (by positivity)
  have ht₀r : t ≤ t₀ := min_le_left ..
  have htL : L*t ≤ 1/4 := by
    apply (mul_le_mul_of_nonneg_left (min_le_right t₀ _) hL).trans
    rw [mul_one_div,div_le_iff₀ (by positivity : 0 < 4*(1+L))]
    linarith
  refine ⟨t,ht,ht₀r.trans ht₀',htL,K,?_⟩
  intro M _ _ _ _ _ _ g hg o φ he hRic a ha f h
  have h₀ := H g hg he a ha R hR hR' (fun w _ => hRic w) (h.scalar 0) (h.smooth 0).contMDiffOn
    (fun w hw => h.harmonic 0 w (by simpa only [comparisonRadius_zero] using hw))
    (fun w hw => (h.bound 0 w (by simpa only [comparisonRadius_zero] using hw)).trans (by
      have heq : R⁻¹^2*R^2 = 1 := by field_simp
      dsimp only [V]; nlinarith [mul_nonneg hA (sq_nonneg R)]))
  refine ⟨fun z hz => (h₀ z (closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right ht₀r hR.le) hz)).1,?_⟩
  intro i z hz
  let c := comparisonRadius R (i+1)
  have hc := comparisonRadius_pos hR (i+1)
  obtain ⟨hs,hh,hb⟩ := h.increment hR i
  have hi := H g hg he a ha c hc ((comparisonRadius_le hR.le _).trans hR') (fun w _ => hRic w)
    _ hs.contMDiffOn hh (fun w hw => (hb w hw).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (sq_nonneg R⁻¹) : 5*A ≤ V) (sq_nonneg c)))
  exact (hi z (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right ht₀r hc.le) hz)).2

end DifferentialGeometry.PoissonHessian
