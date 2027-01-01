import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported

/-! Extending convergence of positive measures from smooth to continuous compact tests. -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Convergence of positive measures on smooth compact tests extends to
continuous compact tests, even when the limit is given as a difference
of two measures finite on compacts. -/
theorem tendsto_integral_continuous_of_smooth_tests
    (ν : ℕ → Measure M) (P N : Measure M) [∀ j, IsFiniteMeasureOnCompacts (ν j)]
    [IsFiniteMeasureOnCompacts P] [IsFiniteMeasureOnCompacts N]
    (h : ∀ g : C^∞⟮I, M; ℝ⟯, HasCompactSupport (g : M → ℝ) →
      Tendsto (fun j => ∫ x, g x ∂ν j) atTop (𝓝 ((∫ x, g x ∂P) - ∫ x, g x ∂N)))
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun j => ∫ x, f x ∂ν j) atTop (𝓝 ((∫ x, f x ∂P) - ∫ x, f x ∂N)) := by
  obtain ⟨χ, hχ, hχc, hχ1, _, hχr⟩ := Analysis.exists_mfd_bump
    (I := I) hc isOpen_univ (subset_univ _)
  have hχ0 x : 0 ≤ χ x := (hχr (mem_range_self x)).1
  let cP := ∫ x, χ x ∂P
  let cN := ∫ x, χ x ∂N
  have hcP : 0 ≤ cP := integral_nonneg hχ0
  have hcN : 0 ≤ cN := integral_nonneg hχ0
  have hlim := h ⟨χ, hχ⟩ hχc
  have hbound : ∀ᶠ j in atTop, (∫ x, χ x ∂ν j) < cP + 1 :=
    hlim.eventually_lt_const (show cP - cN < cP + 1 by linarith)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (2 * (2 * cP + cN + 1))
  have hden : 0 < 2 * cP + cN + 1 := by linarith
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hden)
  have hδε : δ * (2 * cP + cN + 1) = ε / 2 := by
    dsimp only [δ]
    field_simp [hden.ne']
  obtain ⟨g, hg, hgs⟩ := hf.exists_contMDiff_approx I (⊤ : ℕ∞) continuous_const (fun _ => hδ)
  have hgc : HasCompactSupport (g : M → ℝ) := hc.mono hgs
  have herror x : |f x - g x| ≤ δ * χ x := by
    by_cases hx : x ∈ tsupport f
    · have hx1 := (hχ1.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds
      rw [show χ x = 1 from hx1, mul_one, abs_sub_comm, ← Real.dist_eq]
      exact (hg x).le
    · have hfx := image_eq_zero_of_notMem_tsupport hx
      have hgx : g x = 0 := Function.notMem_support.mp (fun hxg => hx (subset_tsupport _ (hgs hxg)))
      rw [hfx, hgx, sub_self, abs_zero]
      exact mul_nonneg hδ.le (hχ0 x)
  have hmass (τ : Measure M) [IsFiniteMeasureOnCompacts τ] :
      |(∫ x, f x ∂τ) - ∫ x, g x ∂τ| ≤ δ * ∫ x, χ x ∂τ := by
    have hfint := hf.integrable_of_hasCompactSupport hc (μ := τ)
    have hgint := g.contMDiff.continuous.integrable_of_hasCompactSupport hgc (μ := τ)
    have hχint := hχ.continuous.integrable_of_hasCompactSupport hχc (μ := τ)
    rw [← integral_sub hfint hgint, ← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans (integral_mono (hfint.sub hgint).abs
      (hχint.const_mul δ) herror)
  have hgclose := Metric.tendsto_nhds.mp (h g hgc) (ε / 2) (half_pos hε)
  filter_upwards [hbound, hgclose] with j hj hg'
  rw [Real.dist_eq, abs_lt] at hg' ⊢
  have h1 := abs_le.mp (hmass (ν j))
  have h2 := abs_le.mp (hmass P)
  have h3 := abs_le.mp (hmass N)
  have hj' := mul_le_mul_of_nonneg_left hj.le hδ.le
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hg'.1, hg'.2, hδε, hj']

end DifferentialGeometry
