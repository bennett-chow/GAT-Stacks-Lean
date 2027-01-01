/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentOffDiagonalPhysicalGaussian
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianCompactNormalization
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianInitialPairAlgebra
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
import DifferentialGeometry.Geometry.Metric.Comparison.CompactLowerBound
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-! # A genuine finite pair-Gaussian seed on each original compact source

Only the starting constants depend on the closed flow and fixed source time.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual closed-flow kernel has a finite pair Gaussian in its original
physical source metric, uniformly over later times and all three poles. -/
theorem closedRicciKernel_exists_fixed_source_pair_gaussian
    {g : ℝ → SmoothRiemannianMetric I M} {a b s : ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.IsRicciFlowOn g (Icc a b)) (hab : a < b)
    (hK : IsEvolvingHeatKernel g a b K) (hdim : 2 ≤ Module.finrank ℝ E)
    (has : a ≤ s) :
    ∃ Q Z : ℝ, 0 < Q ∧ 0 < Z ∧ ∀ t : ℝ, s < t → t ≤ b → ∀ x y₁ y₂ : M,
      K x t y₁ s * K x t y₂ s ≤ Z * (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (g s) y₁ y₂).toReal ^ 2 / (Q * (t - s))) := by
  obtain ⟨Λ, C, hΛ, hC, hphys⟩ := closedRicciKernel_exists_physical_gaussian hflow hab hK hdim
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  obtain ⟨κ, hκ, hRic⟩ := exists_ricci_bound (g b)
  obtain ⟨A, hA, hdimensional⟩ := compact_two_volume_gaussian_dimensional_normalization
    (g b) hdim hκ (sub_pos.mpr hab) hΛpos hC.le
    (fun z v => by simpa only [neg_mul] using (abs_le.mp (hRic z v)).1)
  obtain ⟨c, hc, hquad⟩ := metric_lower_on isCompact_univ (g b) (g s)
  refine ⟨32 * Λ / c, A ^ 2, by positivity, sq_pos_of_pos hA, ?_⟩
  intro t hst htb x y₁ y₂
  let τ := t - s
  have hτ : 0 < τ := sub_pos.mpr hst
  have hτH : τ ≤ b - a := sub_le_sub htb has
  have hsingle (y : M) : K x t y s ≤ A * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-(riemannianEDistOf (g b) x y).toReal ^ 2 / (16 * Λ * τ)) :=
    hdimensional x y τ (K x t y s) hτ hτH (hphys s t has hst htb x y)
  have hd := ENNReal.toReal_mono (riemannianEDistOf_ne_top (g b) y₁ y₂)
    (le_edistOf_of_quad (g s) (g b) hc (fun z v => hquad z (mem_univ z) v) y₁ y₂)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg c)] at hd
  have ht := riemannianEDistOf_toReal_triangle (g b) y₁ x y₂
    (riemannianEDistOf_ne_top (g b) y₁ x) (riemannianEDistOf_ne_top (g b) x y₂)
  rw [riemannianEDistOf_comm (g b) y₁ x] at ht
  have hp := pair_gaussian_of_two_reference_gaussians
    (hK.positive s t has hst htb x y₂).le
    (mul_nonneg hA.le (Real.rpow_pos_of_pos hτ _).le)
    (by positivity : 0 < 16 * Λ * τ) hc ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg (hd.trans ht) (hsingle y₁) (hsingle y₂)
  have hpow : (τ ^ (-(Module.finrank ℝ E : ℝ) / 2)) ^ 2 =
      τ ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [pow_two, ← Real.rpow_add hτ]
    congr 1
    ring
  rw [mul_pow, hpow] at hp
  have he : -c * (riemannianEDistOf (g s) y₁ y₂).toReal ^ 2 / (2 * (16 * Λ * τ)) =
      -(riemannianEDistOf (g s) y₁ y₂).toReal ^ 2 / ((32 * Λ / c) * τ) := by
    field_simp [hc.ne', hΛpos.ne', hτ.ne']
    ring
  rw [he] at hp
  exact hp

end RicciFlow.VolumeDichotomy
