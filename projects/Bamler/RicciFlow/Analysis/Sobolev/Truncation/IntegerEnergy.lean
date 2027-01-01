/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.Truncation.Energy
import RicciFlow.Analysis.Sobolev.Truncation.IntegerMass
import Mathlib.Order.SuccPred.IntervalSucc

/-! # Summing actual dyadic gradient energies and finite-time masses -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The whole integer family of dyadic clipped gradients has finite total
energy bounded by the actual original Dirichlet energy. -/
theorem summable_integral_integer_dyadic_gradient (g : SmoothRiemannianMetric I M)
    {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport f) :
    Summable (fun k : ℤ => ∫ x,
      normGradSqFun g (fun y => levelTruncation ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) (f y)) x
        ∂riemannianVolumeMeasure I M g) ∧
    (∑' k : ℤ, ∫ x,
      normGradSqFun g (fun y => levelTruncation ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) (f y)) x
        ∂riemannianVolumeMeasure I M g) ≤
      ∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g := by
  have hmono : Monotone (fun k : ℤ => (2 : ℝ) ^ k) :=
    fun _ _ h => zpow_le_zpow_right₀ (by norm_num) h
  have hd : Pairwise (fun i j : ℤ =>
      Disjoint (Ioo ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + 1)))
        (Ioo ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)))) :=
    hmono.pairwise_disjoint_on_Ioo_succ
  have hsum (s : Finset ℤ) := sum_integral_energy_levelTruncation_le g hf hc s
    (fun k => (2 : ℝ) ^ k) (fun k => (2 : ℝ) ^ (k + 1))
    (fun k _ => hmono (by omega : k ≤ k + 1)) (fun _ _ _ _ hij => hd hij)
  have hn (k : ℤ) : 0 ≤ ∫ x,
      normGradSqFun g (fun y => levelTruncation ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) (f y)) x
        ∂riemannianVolumeMeasure I M g := integral_nonneg (normGradSqFun_nonneg g _)
  exact ⟨summable_of_sum_le hn hsum, Real.tsum_le_of_sum_le hn hsum⟩

/-- The full dyadic family retains the finite-time mass correction. Its total
is bounded by the original energy plus one third of the original mass divided
by the same positive time horizon. -/
theorem summable_integer_dyadic_energy_mass (g : SmoothRiemannianMetric I M)
    {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport f) {T : ℝ} (hT : 0 < T) :
    Summable (fun k : ℤ =>
      (∫ x, normGradSqFun g
        (fun y => levelTruncation ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) (f y)) x
          ∂riemannianVolumeMeasure I M g) +
      (∫ x, levelTruncation ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) (f x) ^ 2
        ∂riemannianVolumeMeasure I M g) / T) ∧
    (∑' k : ℤ,
      ((∫ x, normGradSqFun g
        (fun y => levelTruncation ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) (f y)) x
          ∂riemannianVolumeMeasure I M g) +
      (∫ x, levelTruncation ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) (f x) ^ 2
        ∂riemannianVolumeMeasure I M g) / T)) ≤
      (∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) +
        (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) / (3 * T) := by
  have hg := summable_integral_integer_dyadic_gradient g hf hc
  have hm := summable_integral_integer_dyadic_mass
    (continuous_of_chart_locallyLipschitz hf).measurable
    (integrable_energy_mass_entropy g hf hc).2.1
  refine ⟨hg.1.add (hm.1.div_const T), ?_⟩
  rw [hg.1.tsum_add (hm.1.div_const T), tsum_div_const]
  have hle := add_le_add hg.2 (div_le_div_of_nonneg_right hm.2 hT.le)
  simpa only [div_div] using hle

end RicciFlow.Analysis.Sobolev
