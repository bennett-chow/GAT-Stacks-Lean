/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.Coupling
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Real

/-! # Exact finite coupling matrices and their integral costs -/

open scoped ENNReal BigOperators
namespace MeasureTheory.Measure

/-- The atomic measure defined by the nonnegative parts of real matrix entries. -/
noncomputable def ofFiniteMatrix {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (γ : A → B → ℝ) : Measure (A × B) :=
  Measure.sum (fun ij : A × B => ENNReal.ofReal (γ ij.1 ij.2) • Measure.dirac ij)

/-- The first marginal singleton mass is the sum of its nonnegative row. -/
theorem ofFiniteMatrix_fst_singleton {A B : Type*} [Finite A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    (γ : A → B → ℝ) (hγ : ∀ i j, 0 ≤ γ i j) (i : A) :
    (ofFiniteMatrix γ).fst {i} = ENNReal.ofReal (∑ j, γ i j) := by
  classical
  let : Fintype A := Fintype.ofFinite A
  rw [Measure.fst_apply (measurableSet_singleton i), ofFiniteMatrix,
    Measure.sum_apply _ (measurable_fst (measurableSet_singleton i)),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => hγ i j)]
  simp [Measure.smul_apply, Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton i)),
    tsum_fintype, Fintype.sum_prod_type, Set.indicator_apply]

/-- The second marginal singleton mass is the sum of its nonnegative column. -/
theorem ofFiniteMatrix_snd_singleton {A B : Type*} [Fintype A] [Finite B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (γ : A → B → ℝ) (hγ : ∀ i j, 0 ≤ γ i j) (j : B) :
    (ofFiniteMatrix γ).snd {j} = ENNReal.ofReal (∑ i, γ i j) := by
  classical
  let : Fintype B := Fintype.ofFinite B
  rw [Measure.snd_apply (measurableSet_singleton j), ofFiniteMatrix,
    Measure.sum_apply _ (measurable_snd (measurableSet_singleton j)),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hγ i j)]
  simp [Measure.smul_apply, Measure.dirac_apply' _ (measurable_snd (measurableSet_singleton j)),
    tsum_fintype, Fintype.sum_prod_type, Set.indicator_apply]
/-- A nonnegative matrix with prescribed finite marginal masses gives an actual coupling. -/
theorem isCoupling_ofFiniteMatrix {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (γ : A → B → ℝ) (hγ : ∀ i j, 0 ≤ γ i j)
    (hr : ∀ i, ∑ j, γ i j = μ.real {i}) (hc : ∀ j, ∑ i, γ i j = ν.real {j}) :
    (ofFiniteMatrix γ).IsCoupling μ ν := by
  constructor
  · apply Measure.ext_iff_singleton.mpr
    intro i
    rw [ofFiniteMatrix_fst_singleton γ hγ i, hr i]
    exact ENNReal.ofReal_toReal (measure_ne_top μ {i})
  · apply Measure.ext_iff_singleton.mpr
    intro j
    rw [ofFiniteMatrix_snd_singleton γ hγ j, hc j]
    exact ENNReal.ofReal_toReal (measure_ne_top ν {j})

/-- Integration against the matrix measure is the finite weighted double sum. -/
theorem lintegral_ofFiniteMatrix {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (γ : A → B → ℝ) (f : A × B → ℝ≥0∞) :
    ∫⁻ ij, f ij ∂ofFiniteMatrix γ =
      ∑ i, ∑ j, ENNReal.ofReal (γ i j) * f (i,j) := by
  simp [ofFiniteMatrix, lintegral_smul_measure,
    lintegral_dirac, Fintype.sum_prod_type]

/-- The nonnegative real matrix cost equals the extended integral cost. -/
theorem lintegral_ofReal_cost_ofFiniteMatrix {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (γ : A → B → ℝ) (hγ : ∀ i j, 0 ≤ γ i j)
    (c : A → B → ℝ) (hc : ∀ i j, 0 ≤ c i j) :
    ∫⁻ ij, ENNReal.ofReal (c ij.1 ij.2) ∂ofFiniteMatrix γ =
      ENNReal.ofReal (∑ i, ∑ j, γ i j * c i j) := by
  rw [lintegral_ofFiniteMatrix,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (hγ i j) (hc i j)))]
  congr 1
  funext i
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hγ i j) (hc i j))]
  simp only [ENNReal.ofReal_mul (hγ _ _)]

/-- The real singleton masses of a finite probability sum to one. -/
theorem sum_probability_singleton_real {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) [IsProbabilityMeasure μ] : ∑ i, μ.real {i} = 1 := by
  simp [sum_measureReal_singleton]
/-- Singleton masses reconstruct every finite measure on a finite product. -/
theorem ofFiniteMatrix_singleton_real {A B : Type*} [Countable A] [Countable B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (Q : Measure (A × B)) [IsFiniteMeasure Q] :
    ofFiniteMatrix (fun i j => Q.real {(i,j)}) = Q := by
  apply Measure.ext_iff_singleton.mpr
  intro ij
  rw [ofFiniteMatrix, Measure.sum_smul_dirac_singleton]
  exact ENNReal.ofReal_toReal (measure_ne_top Q {ij})

/-- A finite coupling gives a matrix with exactly the prescribed real marginal masses. -/
theorem IsCoupling.sum_singleton_real {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    {Q : Measure (A × B)} {μ : Measure A} {ν : Measure B}
    [IsFiniteMeasure Q] (h : Q.IsCoupling μ ν) :
    (∀ i, ∑ j, Q.real {(i,j)} = μ.real {i}) ∧
    (∀ j, ∑ i, Q.real {(i,j)} = ν.real {j}) := by
  constructor
  · intro i
    have he := congrArg ENNReal.toReal
      (ofFiniteMatrix_fst_singleton (fun i j => Q.real {(i,j)}) (fun _ _ => measureReal_nonneg) i)
    rw [ofFiniteMatrix_singleton_real Q, h.fst_eq] at he
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => measureReal_nonneg))] at he
    simpa only [measureReal_def] using he.symm
  · intro j
    have he := congrArg ENNReal.toReal
      (ofFiniteMatrix_snd_singleton (fun i j => Q.real {(i,j)}) (fun _ _ => measureReal_nonneg) j)
    rw [ofFiniteMatrix_singleton_real Q, h.snd_eq] at he
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => measureReal_nonneg))] at he
    simpa only [measureReal_def] using he.symm


end MeasureTheory.Measure
