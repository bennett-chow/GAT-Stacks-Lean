/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Elliptic.MetricExtension
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.SmoothHolderBound

/-! # The actual metric supplies the coordinate gradient-growth constant -/

noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The constant is chosen from the actual smooth metric on one compact chart
set before the potential, its normalization, or its evaluation point. The
calibration hypothesis is the literal age-weighted inverse-metric gradient
square, not a new bound for the potential. -/
theorem exists_coordinate_growth_constant_of_metric_calibration
    (g : SmoothRiemannianMetric I M) (α : M) {K : Set V}
    (hK : IsCompact K) (hKO : K ⊆ chartTargetEuclid (I := I) α)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : V → ℝ) (W : ℝ) (x : V), x ∈ K →
      τ * (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        invGramOnEuclid (I := I) g α i j x *
          fderiv ℝ f x (EuclideanSpace.single i 1) *
          fderiv ℝ f x (EuclideanSpace.single j 1)) ≤ f x - W →
      0 ≤ f x - W ∧ ‖fderiv ℝ f x‖ ^ 2 ≤ C * (f x - W) := by
  obtain ⟨lam, hlam, lower⟩ := exists_uniform_inv_gram_lower_bound_on_compact g α hK hKO
  have positive : 0 < τ * lam := mul_pos hτ hlam
  refine ⟨(τ * lam)⁻¹, inv_pos.mpr positive, ?_⟩
  intro f W x hx calibration
  have normSq : ‖fderiv ℝ f x‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ E),
        (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 := by
    rw [EuclideanMorrey.norm_fderiv_eq_norm_partials_local x, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2 = _
    simp only [Real.norm_eq_abs, sq_abs]
  have hlow := lower x hx (fun i => fderiv ℝ f x (EuclideanSpace.single i 1))
  rw [← normSq] at hlow
  have combined : (τ * lam) * ‖fderiv ℝ f x‖ ^ 2 ≤ f x - W := by
    calc
      _ = τ * (lam * ‖fderiv ℝ f x‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hτ.le
      _ ≤ _ := calibration
  refine ⟨(mul_nonneg positive.le (sq_nonneg _)).trans combined, ?_⟩
  have bound : ‖fderiv ℝ f x‖ ^ 2 ≤ (f x - W) / (τ * lam) :=
    (le_div_iff₀ positive).2 (by simpa only [mul_comm] using combined)
  simpa only [div_eq_mul_inv, mul_comm] using bound

end RicciFlow.VolumeDichotomy.Closing
