/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ImplicitSolution
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp

/-! # Separated solutions of the implicit measure equation

For potentials in separate variables the normalized top measure factors.
The mixed product formula is a geometric input. Here we identify the
exact right side, without comparing either factor to a smooth volume.
-/

open Set

namespace MeasureTheory

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {P : Set (X → ℝ)} {Q : Set (Z → ℝ)} {R : Set (X × Z → ℝ)}
  {m : (X → ℝ) → Measure X} {n : (Z → ℝ) → Measure Z}
  {p : (X × Z → ℝ) → Measure (X × Z)} {h : ℝ} {μ : Measure X} {ν : Measure Z}

/-- The normalized top measure on sums of potentials in separate variables. -/
def IsProductMassOn (P : Set (X → ℝ)) (Q : Set (Z → ℝ)) (R : Set (X × Z → ℝ))
    (m : (X → ℝ) → Measure X) (n : (Z → ℝ) → Measure Z)
    (p : (X × Z → ℝ) → Measure (X × Z)) : Prop :=
  ∀ u ∈ P, ∀ w ∈ Q, (fun y : X × Z => u y.1 + w y.2) ∈ R ∧
    p (fun y => u y.1 + w y.2) = (m u).prod (n w)

/-- Prescribing a positive density for an admissible potential determines
an input for which it solves the implicit step. -/
theorem SolvesExponentialStep.of_density {q w : Z → ℝ}
    (hh : 0 < h) (hw : w ∈ Q) (hq : ∀ z, 0 < q z)
    (mass : n w = ν.withDensity fun z => ENNReal.ofReal (q z)) :
    SolvesExponentialStep Q n ν h (fun z => w z - 2 * h * Real.log (q z)) w := by
  refine ⟨hw, ?_⟩
  rw [mass, exponentialStep]
  congr 1
  funext z
  rw [sub_sub_cancel, mul_div_cancel_left₀ _ (show 2 * h ≠ 0 by positivity), Real.exp_log (hq z)]

variable [SFinite ν]

/-- The right side for a separated sum is a product measure. -/
theorem exponentialStep_prod {a u : X → ℝ} {b w : Z → ℝ}
    (ha : Measurable a) (hu : Measurable u) (hb : Measurable b) (hw : Measurable w) :
    exponentialStep (μ.prod ν) h (fun y => a y.1 + b y.2) (fun y => u y.1 + w y.2) =
      (exponentialStep μ h a u).prod (exponentialStep ν h b w) := by
  unfold exponentialStep
  refine Eq.trans ?_ (prod_withDensity (μ := μ) (ν := ν)
    (((hu.sub ha).div_const (2 * h)).exp.ennreal_ofReal)
    (((hw.sub hb).div_const (2 * h)).exp.ennreal_ofReal)).symm
  congr 1
  funext y
  rw [add_sub_add_comm, add_div, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

/-- The sum of two solutions solves the product problem for the sum
of their inputs, when the geometric product law holds. -/
theorem IsProductMassOn.solve {a u : X → ℝ} {b w : Z → ℝ}
    (split : IsProductMassOn P Q R m n p)
    (su : SolvesExponentialStep P m μ h a u) (sw : SolvesExponentialStep Q n ν h b w)
    (ha : Measurable a) (hu : Measurable u) (hb : Measurable b) (hw : Measurable w) :
    SolvesExponentialStep R p (μ.prod ν) h (fun y => a y.1 + b y.2)
      (fun y => u y.1 + w y.2) := by
  obtain ⟨mem, eq⟩ := split u su.1 w sw.1
  exact ⟨mem, by rw [eq, su.2, sw.2, exponentialStep_prod ha hu hb hw]⟩

end MeasureTheory
