/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.WeightedThirdDerivativeTransport

/-! # Time derivative of the actual finite coupled source: contract -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

/-- A finite source retains its actual value and gains a bounded time derivative. -/
def finiteSourceTimeDerivativeContract {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (a : ι → κ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (U Dt : κ → Lp ℝ 2 μ) (F : ι → Lp ℝ 2 μ),
    (∀ j, HasProductWeakDerivative μ Ω (Dt j) (U j) none) →
    (∀ i, F i =ᵐ[μ] fun p => ∑ j, a i j p * U j p) →
    ∃ Ft : ι → Lp ℝ 2 μ,
      (∑ i, ‖Ft i‖ ^ 2) ≤ C * ((∑ j, ‖U j‖ ^ 2) + ∑ j, ‖Dt j‖ ^ 2) ∧
      ∀ i, HasProductWeakDerivative μ Ω (Ft i) (F i) none ∧
        Ft i =ᵐ[μ] fun p =>
          ∑ j, (a i j p * Dt j p + coefficientJet (a i j) [none] p * U j p)

open private finite_weighted_direction from
  RicciFlow.Analysis.Sobolev.WeightedThirdDerivativeTransport

/-- Differentiate the given finite source, with a coefficient-only joint norm constant. -/
theorem finite_source_time_derivative {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (a : ι → κ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) Ω)
    (hb : ∀ i j, MemLp (a i j) ∞ μ)
    (hd : ∀ i j, MemLp (coefficientJet (a i j) [none]) ∞ μ) :
    finiteSourceTimeDerivativeContract μ Ω a := by
  classical
  choose Cs hCs hs using fun i =>
    finite_weighted_direction μ Ω hΩ (a i) none (ha i) (hb i) (hd i)
  refine ⟨∑ i, Cs i, Finset.sum_nonneg (fun i _ => hCs i), ?_⟩
  intro U Dt F hDt hF
  choose Ft hFn hw he using fun i => hs i U Dt (F i) hDt (hF i)
  refine ⟨Ft, ?_, fun i => ⟨hw i, he i⟩⟩
  calc
    _ ≤ ∑ i, Cs i * ((∑ j, ‖U j‖ ^ 2) + ∑ j, ‖Dt j‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => hFn i
    _ = _ := by rw [Finset.sum_mul]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
