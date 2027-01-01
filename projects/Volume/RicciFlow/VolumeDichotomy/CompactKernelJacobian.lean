/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ComparisonJacobian

/-! # The finite pulled-back kernel density includes the actual Jacobian

A raw local kernel limit and the original covariant metric convergence give
compact uniform convergence of densities relative to the fixed reference
volume. No volume-form convergence is supplied as an additional analytic input.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The actual finite density convergence needed in the two weak-splitting
integrals. `k_j` is the raw closed kernel composed with the actual comparison
map; `G_j` is its actual metric extension. -/
theorem eventually_kernel_times_volumeDensity_difference_le
    (hdim : Module.finrank ℝ E = 4) (R : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℕ → ℝ → SmoothRiemannianMetric I M)
    {C : Set M} (hC : IsCompact C) (S : Set ℝ)
    (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ∈ S,
      metricDerivNormSupOn C 0 (G j t) (g t) R < η)
    {L A B : ℝ} (hL : 0 < L) (hA : 0 < A) (hB : 0 ≤ B)
    (hvol : ∀ t ∈ S, ∀ x ∈ C, riemannianVolumeDensity R (g t) x ≤ A)
    (href : ∀ t ∈ S, ∀ x ∈ C, ∀ v : TangentSpace I x,
      R.inner x v v ≤ L * (g t).inner x v v)
    (k : ℝ → M → ℝ) (K : ℕ → ℝ → M → ℝ)
    (hk : ∀ t ∈ S, ∀ x ∈ C, |k t x| ≤ B)
    (hK : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ∈ S, ∀ x ∈ C,
      |K j t x - k t x| ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ S, ∀ x ∈ C,
      |K j t x * riemannianVolumeDensity R (G j t) x -
        k t x * riemannianVolumeDensity R (g t) x| ≤ ε := by
  let η := min 1 (ε / (A + B + 2))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have herr : η * (A + 1 + B) ≤ ε := calc
    _ ≤ η * (A + B + 2) := mul_le_mul_of_nonneg_left (by linarith) hη.le
    _ ≤ (ε / (A + B + 2)) * (A + B + 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hK η hη,
    eventually_volumeDensity_difference_le hdim R g G hC S hconv hL hA hvol href hη]
    with j hjK hjJ
  intro t ht x hx
  have hJ : |riemannianVolumeDensity R (G j t) x| ≤ A + 1 := by
    rw [abs_of_pos (riemannianVolumeDensity_pos R (G j t) x)]
    have he := (abs_le.mp (hjJ t ht x hx)).2
    have hm := hvol t ht x hx
    linarith
  calc
    _ = |(K j t x - k t x) * riemannianVolumeDensity R (G j t) x +
        k t x * (riemannianVolumeDensity R (G j t) x -
          riemannianVolumeDensity R (g t) x)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ η * (A + 1) + B * η := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul (hjK t ht x hx) hJ (abs_nonneg _) hη.le)
        (mul_le_mul (hk t ht x hx) (hjJ t ht x hx) (abs_nonneg _) hB)
    _ = η * (A + 1 + B) := by ring
    _ ≤ ε := herr

end RicciFlow.VolumeDichotomy
