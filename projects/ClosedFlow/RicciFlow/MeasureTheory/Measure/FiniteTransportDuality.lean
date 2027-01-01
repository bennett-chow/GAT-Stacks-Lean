/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Transport.FiniteDuality
import RicciFlow.Analysis.Transport.FinitePotential
import RicciFlow.MeasureTheory.Measure.FiniteCouplingMatrix
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Finite transport duality for actual probability measures -/

open scoped ENNReal NNReal BigOperators
namespace MeasureTheory.Measure

/-- A bound on all finite feasible dual objectives gives an actual coupling with that cost bound. -/
theorem exists_isCoupling_cost_le_of_finite_dual_bound
    {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : A → B → ℝ) (hc : ∀ i j, 0 ≤ c i j) (C : ℝ)
    (hdual : ∀ (α : A → ℝ) (β : B → ℝ), (∀ i j, α i + β j ≤ c i j) →
      (∑ i, μ.real {i} * α i) + ∑ j, ν.real {j} * β j ≤ C) :
    ∃ Q : Measure (A × B), Q.IsCoupling μ ν ∧
      (∫⁻ ij, ENNReal.ofReal (c ij.1 ij.2) ∂Q) ≤ ENNReal.ofReal C := by
  obtain ⟨γ,hγ,hr,hcol,hcost⟩ :=
    (FiniteTransport.exists_coupling_matrix_cost_le_iff (fun i => μ.real {i})
      (fun j => ν.real {j}) c C (fun _ => measureReal_nonneg)
      (fun _ => measureReal_nonneg) (Measure.sum_probability_singleton_real μ)
      (Measure.sum_probability_singleton_real ν)).2 hdual
  refine ⟨Measure.ofFiniteMatrix γ,Measure.isCoupling_ofFiniteMatrix μ ν γ hγ hr hcol,?_⟩
  rw [Measure.lintegral_ofReal_cost_ofFiniteMatrix γ hγ c hc]
  exact ENNReal.ofReal_le_ofReal hcost

/-- Finite probabilities have a truncated-cost coupling under the bounded Lipschitz test bound. -/
theorem exists_isCoupling_truncated_cost_le_of_finite_tests
    {A B X : Type*} [Finite A] [Finite B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] [PseudoMetricSpace X]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : A → X) (b : B → X) (R : ℝ≥0) (C : ℝ)
    (htest : ∀ f : BoundedContinuousFunction X ℝ, LipschitzWith 1 f →
      (∀ x y, f x ≤ f y + R) →
      (∫ i, f (a i) ∂μ) - (∫ j, f (b j) ∂ν) ≤ C) :
    ∃ Q : Measure (A × B), Q.IsCoupling μ ν ∧
      (∫⁻ ij, min (edist (a ij.1) (b ij.2)) (R : ℝ≥0∞) ∂Q) ≤ ENNReal.ofReal C := by
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  let : Nonempty B := nonempty_of_isProbabilityMeasure ν
  obtain ⟨Q,hQ,hcost⟩ := exists_isCoupling_cost_le_of_finite_dual_bound μ ν
    (fun i j => min (dist (a i) (b j)) (R : ℝ))
    (fun _ _ => le_min dist_nonneg R.coe_nonneg) C (by
      intro α β hab
      let f := FiniteTransport.boundedPotential b β R
      have ha (i : A) : α i ≤ f (a i) := by
        change α i ≤ ⨅ j, min (dist (a i) (b j)) (R : ℝ) - β j
        exact le_ciInf (fun j => by have := hab i j; linarith)
      have hb (j : B) : β j ≤ -f (b j) := by
        have := FiniteTransport.potential_at_atom b β R j
        change β j ≤ -FiniteTransport.potential b β R (b j)
        linarith
      have hobj : (∑ i, μ.real {i} * α i) + ∑ j, ν.real {j} * β j ≤
          (∫ i, f (a i) ∂μ) - (∫ j, f (b j) ∂ν) := by
        rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
        simp only [smul_eq_mul]
        calc
          _ ≤ (∑ i, μ.real {i} * f (a i)) + ∑ j, ν.real {j} * (-f (b j)) :=
            add_le_add
              (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ha i) measureReal_nonneg))
              (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hb j) measureReal_nonneg))
          _ = _ := by simp [mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
      exact hobj.trans (htest f (FiniteTransport.boundedPotential_lipschitz b β R)
        (FiniteTransport.potential_oscillation b β R)))
  refine ⟨Q,hQ,?_⟩
  simpa only [ENNReal.ofReal_min, ← edist_dist, ENNReal.ofReal_coe_nnreal] using hcost

end MeasureTheory.Measure
