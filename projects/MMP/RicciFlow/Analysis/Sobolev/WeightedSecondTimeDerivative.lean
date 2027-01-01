/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.WeightedThirdDerivativeTransport

/-! # Second time derivative of a weighted scalar: contract -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

/-- Second time derivative of the prescribed first derivative of a weighted scalar. -/
def weightedSecondTimeDerivativeContract {n : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ U Dt Dtt V : Lp ℝ 2 μ,
    HasProductWeakDerivative μ Ω Dt U none →
    HasProductWeakDerivative μ Ω Dtt Dt none →
    HasProductWeakDerivative μ Ω V (fun p => w p * U p) none →
    ∃ Q : Lp ℝ 2 μ,
      ‖Q‖ ^ 2 ≤ C * (‖U‖ ^ 2 + ‖Dt‖ ^ 2 + ‖Dtt‖ ^ 2) ∧
      HasProductWeakDerivative μ Ω Q V none ∧
      Q =ᵐ[μ] fun p => w p * Dtt p +
        2 * coefficientJet w [none] p * Dt p + coefficientJet w [none, none] p * U p

open private finite_weighted_direction from
  RicciFlow.Analysis.Sobolev.WeightedThirdDerivativeTransport
open private scalarLpMultiplier scalarLpMultiplier_coeFn coefficient_jet_smooth
  product_weak_derivative_unique product_weak_derivative_congr from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

/-- The prescribed weighted first derivative has the actual second product-rule derivative. -/
theorem weighted_second_time_derivative {n : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω) (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ContDiffOn ℝ ∞ w Ω)
    (hb : ∀ z, z.length ≤ 2 → MemLp (coefficientJet w z) ∞ μ) :
    weightedSecondTimeDerivativeContract μ Ω w := by
  classical
  let a : Fin 2 → ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    ![w, coefficientJet w [none]]
  have ha (k) : ContDiffOn ℝ ∞ (a k) Ω := by
    fin_cases k
    · exact hw
    · exact coefficient_jet_smooth hΩ hw [none]
  have ha₀ (k) : MemLp (a k) ∞ μ := by
    fin_cases k
    · exact hb [] (by simp)
    · exact hb [none] (by simp)
  have ha₁ (k) : MemLp (coefficientJet (a k) [none]) ∞ μ := by
    fin_cases k
    · exact hb [none] (by simp)
    · exact hb [none, none] (by simp)
  choose C hC hsecond using finite_weighted_direction μ Ω hΩ a none ha ha₀ ha₁
  choose _C₁ _hC₁ hfirst using finite_weighted_direction μ Ω hΩ
    (fun _ : Unit => w) none (fun _ => hw)
    (fun _ => hb [] (by simp)) (fun _ => hb [none] (by simp))
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro U Dt Dtt V ht htt hv
  let F := scalarLpMultiplier (hb [] (by simp)) U
  have hF : F =ᵐ[μ] fun p => w p * U p := scalarLpMultiplier_coeFn (hb [] (by simp)) U
  choose G _hGn hG hGe using hfirst (fun _ => U) (fun _ => Dt) F
    (fun _ => ht) (by simpa only [Fintype.sum_unique] using hF)
  have hVG := product_weak_derivative_unique hΩ hμΩ hv
    (product_weak_derivative_congr hG hF EventuallyEq.rfl)
  have hV : V =ᵐ[μ] fun p => w p * Dt p + coefficientJet w [none] p * U p := by
    rw [hVG]
    simpa only [Fintype.sum_unique] using hGe
  have hd (k : Fin 2) : HasProductWeakDerivative μ Ω
      (![Dtt, Dt] k) (![Dt, U] k) none := by
    fin_cases k
    · exact htt
    · exact ht
  choose Q hQn hQ hQe using hsecond ![Dt, U] ![Dtt, Dt] V hd
    (by simpa only [a, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hV)
  refine ⟨Q, ?_, hQ, ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hQn
    nlinarith only [hQn, mul_nonneg hC (sq_nonneg ‖U‖),
      mul_nonneg hC (sq_nonneg ‖Dtt‖)]
  · filter_upwards [hQe] with p hp
    simp only [a, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      coefficientJet] at hp ⊢
    nlinarith only [hp]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
