import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Derivative decay under positive Euclidean dilations -/
noncomputable section
open Set
open scoped Topology

namespace IndexTheory
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An invertible scalar dilation transforms every actual iterated derivative
by the corresponding scalar power. No regularity away from the evaluation
point is required; in particular, coefficients defined only on an exterior
may be extended arbitrarily across the excluded ball. -/
theorem iteratedFDeriv_comp_nonzero_smul (f : E → F) {R : ℝ} (hR : R ≠ 0)
    (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (fun y => f (R • y)) x = R ^ k • iteratedFDeriv ℝ k f (R • x) := by
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 R hR)
  have h := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (e x)) k
  simp only [preimage_univ,iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ k (fun y => f (R • y)) x =
    (iteratedFDeriv ℝ k f (R • x)).compContinuousLinearMap (fun _ => (e : E →L[ℝ] E)) at h
  rw [h]
  ext v
  change iteratedFDeriv ℝ k f (R • x) (fun j => R • v j) = _
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

/-- Exact operator norm of the rescaled derivative under a positive dilation. -/
theorem norm_iteratedFDeriv_comp_pos_smul (f : E → F) {R : ℝ} (hR : 0 < R)
    (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y => f (R • y)) x‖ = R ^ k * ‖iteratedFDeriv ℝ k f (R • x)‖ := by
  rw [iteratedFDeriv_comp_nonzero_smul f hR.ne',norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hR.le k)]

/-- Exterior derivative decay gives a uniform rescaled derivative estimate
outside any fixed positive inner radius. The constant is independent of the
dilation parameter, and the original exterior threshold is retained. -/
theorem norm_iteratedFDeriv_rescale_le
    (f : E → F) {C τ R₀ a R : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (ha : 0 < a) (hR : 0 < R) (hthreshold : R₀ ≤ R * a)
    (k : ℕ)
    (hdecay : ∀ y : E, R₀ ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k f y‖ ≤ C * ‖y‖ ^ (-τ - (k : ℝ)))
    {x : E} (hx : a ≤ ‖x‖) :
    ‖iteratedFDeriv ℝ k (fun y => f (R • y)) x‖ ≤
      (C * a ^ (-τ - (k : ℝ))) * R ^ (-τ) := by
  have hnorm : ‖R • x‖ = R * ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
  have hdom : R₀ ≤ ‖R • x‖ := by
    rw [hnorm]
    exact hthreshold.trans (mul_le_mul_of_nonneg_left hx hR.le)
  have hscale : R ^ k * (R * ‖x‖) ^ (-τ - (k : ℝ)) =
      ‖x‖ ^ (-τ - (k : ℝ)) * R ^ (-τ) := by
    rw [Real.mul_rpow hR.le (norm_nonneg x),Real.rpow_sub_natCast hR.ne']
    field_simp
  rw [norm_iteratedFDeriv_comp_pos_smul f hR]
  calc
    _ ≤ R ^ k * (C * ‖R • x‖ ^ (-τ - (k : ℝ))) :=
      mul_le_mul_of_nonneg_left (hdecay (R • x) hdom) (pow_nonneg hR.le k)
    _ = C * (‖x‖ ^ (-τ - (k : ℝ)) * R ^ (-τ)) := by
      rw [hnorm,← mul_assoc,mul_comm (R ^ k) C,mul_assoc,hscale]
    _ ≤ C * (a ^ (-τ - (k : ℝ)) * R ^ (-τ)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hR.le _)
      exact Real.rpow_le_rpow_of_nonpos ha hx (by linarith [Nat.cast_nonneg (α := ℝ) k])
    _ = _ := (mul_assoc _ _ _).symm

/-- A finite order of exterior jet decay gives the same finite order of
uniform decay after rescaling. It requires no derivative beyond order `N`. -/
theorem norm_iteratedFDeriv_rescale_le_uniform
    (f : E → F) {C τ R₀ a R : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hR : 0 < R) (hthreshold : R₀ ≤ R * a)
    (N : ℕ)
    (hdecay : ∀ k : ℕ, k ≤ N → ∀ y : E, R₀ ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k f y‖ ≤ C * ‖y‖ ^ (-τ - (k : ℝ))) :
    ∀ k : ℕ, k ≤ N → ∀ x : E, a ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ k (fun y => f (R • y)) x‖ ≤
        (C * a ^ (-τ - (N : ℝ))) * R ^ (-τ) := by
  intro k hk x hx
  refine (norm_iteratedFDeriv_rescale_le f hC hτ ha hR hthreshold k (hdecay k hk) hx).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hR.le _)
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow_of_exponent_ge ha ha1
  exact sub_le_sub_left (by exact_mod_cast hk) (-τ)

end IndexTheory
