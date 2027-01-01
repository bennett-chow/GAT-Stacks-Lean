/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ImplicitSolution
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import RicciFlow.Analysis.Elliptic.LogVolumeConcave
import RicciFlow.Analysis.Elliptic.AffineLeviMatrix

/-! # Changing the reference measure without losing the common density -/

open Filter

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {τ μ : Measure X} {f g d : X → ℝ}

/-- Adding two log densities gives the same measure as applying
their positive weights successively. -/
theorem exp_density_add (τ : Measure X) (hf : Measurable f) (hg : Measurable g) :
    (τ.withDensity fun x => ENNReal.ofReal (Real.exp (f x))).withDensity
      (fun x => ENNReal.ofReal (Real.exp (g x))) =
        τ.withDensity fun x => ENNReal.ofReal (Real.exp (f x + g x)) := by
  rw [← withDensity_mul _ hf.exp.ennreal_ofReal hg.exp.ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.mul_apply, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Undo a known positive weight to read the log density of the
original reference measure. Its independent specification is unnecessary. -/
theorem remove_exp_density (hf : Measurable f) (hg : Measurable g)
    (eq : (τ.withDensity fun x => ENNReal.ofReal (Real.exp (f x))) =
      μ.withDensity fun x => ENNReal.ofReal (Real.exp (g x))) :
    μ = τ.withDensity fun x => ENNReal.ofReal (Real.exp (f x - g x)) := by
  have e := exp_density_add τ hf hg.neg
  rw [eq, exp_density_add μ hg hg.neg] at e
  have cancel : (fun x => ENNReal.ofReal (Real.exp (g x + (-g) x))) = 1 := by
    funext x
    simp
  rw [cancel, withDensity_one] at e
  simpa only [Pi.neg_apply, sub_eq_add_neg] using e

/-- Equality of two measures with measurable exponential densities
gives equality of log densities almost everywhere. -/
theorem log_density_ae [SigmaFinite τ] (hf : Measurable f) (hg : Measurable g)
    (eq : (τ.withDensity fun x => ENNReal.ofReal (Real.exp (f x))) =
      τ.withDensity fun x => ENNReal.ofReal (Real.exp (g x))) :
    ∀ᵐ x ∂τ, f x = g x := by
  have e := (withDensity_eq_iff_of_sigmaFinite hf.exp.ennreal_ofReal.aemeasurable
    hg.exp.ennreal_ofReal.aemeasurable).mp eq
  filter_upwards [e] with x hx
  apply Real.exp_injective
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using congrArg ENNReal.toReal hx

end MeasureTheory

/-! # A geometric-mean lower bound gives a subsolution -/

open Filter

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {τ μ ν : Measure X}
  {p q r a b : X → ℝ}

/-- Read the common reference measure from the first density equation.
Use the second one to identify the difference of the two logarithms
almost everywhere for the chart measure. -/
theorem log_density_difference [SigmaFinite τ] (hp : Measurable p) (hq : Measurable q)
    (ha : Measurable a) (hb : Measurable b)
    (pa : (τ.withDensity fun x => ENNReal.ofReal (Real.exp (p x))) =
      μ.withDensity fun x => ENNReal.ofReal (Real.exp (a x)))
    (qb : (τ.withDensity fun x => ENNReal.ofReal (Real.exp (q x))) =
      μ.withDensity fun x => ENNReal.ofReal (Real.exp (b x))) :
    ∀ᵐ x ∂τ, q x = (p x - a x) + b x := by
  rw [remove_exp_density hp ha pa,
    exp_density_add (f := fun x => p x - a x) τ (hp.sub ha) hb] at qb
  exact log_density_ae hq ((hp.sub ha).add hb) qb

/-- Concavity of the log density with respect to the chart volume
implies the lower bound with respect to the prescribed measure.
There is no smoothness assumption on the ratio of the measures. -/
theorem volume_subsolution [SigmaFinite τ] (hp : Measurable p) (hq : Measurable q)
    (ha : Measurable a) (hb : Measurable b)
    (pa : (τ.withDensity fun x => ENNReal.ofReal (Real.exp (p x))) =
      μ.withDensity fun x => ENNReal.ofReal (Real.exp (a x)))
    (qb : (τ.withDensity fun x => ENNReal.ofReal (Real.exp (q x))) =
      μ.withDensity fun x => ENNReal.ofReal (Real.exp (b x)))
    {s t : ℝ} (sum : s + t = 1)
    (lower : ∀ x, s * p x + t * q x ≤ r x) :
    (μ.withDensity fun x => ENNReal.ofReal (Real.exp (s * a x + t * b x))) ≤
      τ.withDensity fun x => ENNReal.ofReal (Real.exp (r x)) := by
  have d := log_density_difference hp hq ha hb pa qb
  rw [remove_exp_density hp ha pa,
    exp_density_add (f := fun x => p x - a x) (g := fun x => s * a x + t * b x)
      τ (hp.sub ha) ((measurable_const.mul ha).add (measurable_const.mul hb))]
  apply withDensity_mono
  filter_upwards [d] with x hx
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  refine le_trans (le_of_eq ?_) (lower x)
  rw [hx]
  linear_combination (a x - p x) * sum

end MeasureTheory

/-! # Concavity of the actual smooth top coefficient -/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ContDiff

namespace Matrix.PosDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

/-- Positive eigenvalues give a positive real determinant in every
dimension, including the empty product. -/
theorem real_det_pos (ha : A.PosDef) : 0 < A.det.re := by
  have det : A.det = ((∏ i, ha.1.eigenvalues i : ℝ) : ℂ) := by
    rw [ha.1.det_eq_prod_eigenvalues, Complex.ofReal_prod]
    rfl
  rw [det, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ => ha.eigenvalues_pos i

/-- The factor converting the determinant to the top power is
independent of the potential. -/
theorem topCoefficient_pos (ha : A.PosDef) : 0 < A.topCoefficient :=
  mul_pos (by positivity) ha.real_det_pos

/-- The logarithm of the factorial contributes exactly once. -/
theorem log_top_concave (ha : A.PosDef) (hb : B.PosDef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s + t = 1) :
    s * Real.log A.topCoefficient + t * Real.log B.topCoefficient ≤
      Real.log (s • A + t • B).topCoefficient := by
  have pos : IsStrictlyPositive (s • A + t • B) :=
    CFC.concaveOn_log.1 ha.isStrictlyPositive hb.isStrictlyPositive hs ht st
  have fac : ((Fintype.card ι).factorial : ℝ) ≠ 0 := by positivity
  unfold topCoefficient
  rw [Real.log_mul fac ha.real_det_pos.ne', Real.log_mul fac hb.real_det_pos.ne',
    Real.log_mul fac (Matrix.isStrictlyPositive_iff_posDef.mp pos).real_det_pos.ne']
  linear_combination ha.log_volume_concave hb hs ht st +
    Real.log ((Fintype.card ι).factorial : ℝ) * st

end Matrix.PosDef

namespace MeasureTheory.RegularMassChart

variable {X Y : Type*} [MeasurableSpace X] {n : ℕ} {C : RegularMassChart X Y n}
  {u v : X → ℝ} {τ : Measure X} {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}

/-- Smoothness and the top-power law at the regular points of a
single output. Positivity concerns the solved metric. -/
structure HasPositiveVolume (C : RegularMassChart X Y n) (τ : Measure X)
    (m : (X → ℝ) → Measure X) (u : X → ℝ) : Prop where
  smooth : ∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0
  positive : ∀ x, (C.spatialMatrix u x).PosDef
  measurable : Measurable (fun x => (C.spatialMatrix u x).topCoefficient)
  law : m u = τ.withDensity fun x => ENNReal.ofReal (C.spatialMatrix u x).topCoefficient

/-- The volume formula can be written with a real log density,
without a convention at degeneracies. -/
theorem HasPositiveVolume.log_law (h : C.HasPositiveVolume τ m u) :
    m u = τ.withDensity fun x =>
      ENNReal.ofReal (Real.exp (Real.log (C.spatialMatrix u x).topCoefficient)) := by
  simp only [Real.exp_log (h.positive _).topCoefficient_pos]
  exact h.law

/-- Matrix concavity at the chosen center of each chart, using
the derivatives of the actual interpolated potential. -/
theorem HasPositiveVolume.lower (hu : C.HasPositiveVolume τ m u)
    (hv : C.HasPositiveVolume τ m v)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s + t = 1) (x : X) :
    s * Real.log (C.spatialMatrix u x).topCoefficient +
      t * Real.log (C.spatialMatrix v x).topCoefficient ≤
      Real.log (C.spatialMatrix (fun y => s * u y + t * v y) x).topCoefficient := by
  rw [C.spatialMatrix_mix x (hu.smooth x) (hv.smooth x) st]
  exact (hu.positive x).log_top_concave (hv.positive x) hs ht st

end MeasureTheory.RegularMassChart
