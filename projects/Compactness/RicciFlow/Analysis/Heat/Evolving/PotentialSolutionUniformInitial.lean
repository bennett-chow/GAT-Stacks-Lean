/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionInitialEstimate
import RicciFlow.Geometry.Metric.Family.CompactTestLaplacianBound
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Uniform short-time convergence for genuine potential solutions

One time modulus works for every original initial time and every actual
classical solution with the fixed continuous datum. The metric has precisely
local closed-slab smoothness and the potential is merely continuous there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless]
open RicciFlow.Geometry.Metric.Family RicciFlow.Geometry.Operator

/-- All actual potential solutions with one continuous datum approach it
uniformly in space and uniformly over initial times in the original slab.
No spatial regularity of that datum or time derivative of the potential is required. -/
theorem potential_solutions_uniform_short_time
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) {a b : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ))
    (φ : M → ℝ) (hφ : Continuous φ) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ico a b, ∀ u : ℝ → M → ℝ,
      IsPotentialHeatSolution g Q s b φ u → ∀ t ∈ Icc s b, t - s < δ → ∀ x,
        dist (u t x) (φ x) < ε := by
  intro ε hε
  obtain ⟨ψ, hψφ, _⟩ := hφ.exists_contMDiff_approx I (⊤ : ℕ∞) continuous_const
    (fun _ => show (0 : ℝ) < ε / 4 by positivity)
  obtain ⟨C₀, hC₀, hΔ⟩ := exists_uniform_abs_laplacian_bound_of_compact_test g isCompact_Icc
    (uniqueDiffOn_Icc hab) hg ψ.contMDiff (HasCompactSupport.of_compactSpace _)
  obtain ⟨A₀, hA₀⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hQ
  obtain ⟨P₀, hP₀⟩ :=
    isCompact_univ.exists_bound_of_continuousOn ψ.contMDiff.continuous.continuousOn
  let A := max A₀ 0
  let P := max P₀ 0
  let C := C₀ + A * P
  let D := 2 * (C + A * (ε / 4))
  have hA : 0 ≤ A := le_max_right _ _
  have hP : 0 ≤ P := le_max_right _ _
  have hC : 0 ≤ C := add_nonneg hC₀ (mul_nonneg hA hP)
  have hD : 0 ≤ D :=
    mul_nonneg (by norm_num) (add_nonneg hC (mul_nonneg hA (by positivity)))
  have hQB (r : ℝ) (hr : r ∈ Icc a b) (y : M) : |Q r y| ≤ A :=
    (hA₀ (r, y) ⟨hr, mem_univ y⟩).trans (le_max_left _ _)
  have hPB (y : M) : |ψ y| ≤ P := (hP₀ y (mem_univ y)).trans (le_max_left _ _)
  have hgen (r : ℝ) (hr : r ∈ Icc a b) (y : M) :
      |laplacianSubPotential (g r) (Q r) ψ y| ≤ C := by
    calc
      _ ≤ |sliceLaplacian g r ψ y| + |Q r y * ψ y| := abs_sub _ _
      _ = |sliceLaplacian g r ψ y| + |Q r y| * |ψ y| := by rw [abs_mul]
      _ ≤ C₀ + A * P := add_le_add (hΔ r hr y)
        (mul_le_mul (hQB r hr y) (hPB y) (abs_nonneg _) hA)
  refine ⟨min (1 / (2 * (A + 1))) ((ε / 2) / (D + 1)), by positivity, ?_⟩
  intro s hs u hu t ht hgap x
  have hg1 : t - s < 1 / (2 * (A + 1)) := hgap.trans_le (min_le_left _ _)
  have hg2 : t - s < (ε / 2) / (D + 1) := hgap.trans_le (min_le_right _ _)
  have hsmall : A * (t - s) ≤ 1 / 2 := by
    have hh := (lt_div_iff₀ (show 0 < 2 * (A + 1) by positivity)).mp hg1
    nlinarith [ht.1]
  have he : ∀ y, |φ y - ψ y| ≤ ε / 4 := fun y => by
    have h := (hψφ y).le
    simpa only [Real.dist_eq, abs_sub_comm] using h
  have huest := (hu.restrict_end ht.2).abs_sub_test_le_short_time
    (ψ.contMDiff.of_le (by simp)) A C (ε / 4) hA hC (by positivity) hsmall
    (fun r hr y => by
      have hh := neg_le_abs (Q r y)
      linarith [hQB r ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩ y])
    (fun r hr y => hgen r ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩ y) he
    t ⟨ht.1, le_rfl⟩ x
  have hb : (D + 1) * (t - s) < ε / 2 := by
    have hh := (lt_div_iff₀ (show 0 < D + 1 by positivity)).mp hg2
    nlinarith
  have htri := abs_sub_le (u t x) (ψ x) (φ x)
  have hsmallφ : |ψ x - φ x| < ε / 4 := by simpa only [Real.dist_eq] using hψφ x
  change |u t x - ψ x| ≤ ε / 4 + D * (t - s) at huest
  rw [Real.dist_eq]
  nlinarith [ht.1]

end RicciFlow.Analysis.Heat.Evolving
