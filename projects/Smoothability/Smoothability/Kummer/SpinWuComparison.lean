/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Kummer.SpinThomComparison
public import Smoothability.Kummer.WuClassCore
public import Smoothability.Kummer.SpinSingularObstruction
public import Smoothability.Topology.ThomSquareParity
/-! # The actual Kummer Wu class, Spin obstruction and whole integral parity.

The actual Spin frames force the original tangent Thom square to vanish. The original
relative-to-diagonal comparison and slant formula then force the independently defined Wu
class to vanish. This proves the equality with the original tangent Spin lifting obstruction
and the evenness of the whole original integral intersection form.
-/
public section
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold
namespace Smoothability.Kummer

/-- The independently defined original cohomological Wu class of the Kummer surface is zero. -/
theorem surfaceWuTwo_eq_zero : surfaceWuTwo = 0 :=
  cohomologicalWuTwo_eq_zero_of_thom_square_zero 𝓘(ℝ, ℂ × ℂ) Surface (by simp)
    negativeExceptionalFundamentalClass negativeExceptionalFundamentalClass_isFundamental
    surface_tangent_thom_square_zero

/-- The original Kummer Wu class equals its genuine tangent Spin lifting obstruction. -/
theorem surfaceWuTwo_eq_spinSingularObstruction :
    surfaceWuTwo = surfaceSpinSingularObstruction :=
  surfaceWuTwo_eq_zero.trans surfaceSpinSingularObstruction_eq_zero.symm

/-- Every class of the whole original integral intersection form has even square. -/
theorem surface_integralIntersection_even :
    ∀ a : IntegralH2 Surface, Even (intersectionForm negativeExceptionalFundamentalClass a a) :=
  (integralIntersection_even_iff_cohomologicalWuTwo_zero negativeExceptionalFundamentalClass
    negativeExceptionalFundamentalClass_isFundamental).mpr surfaceWuTwo_eq_zero

/-- The full original integral intersection lattice is even. -/
theorem surface_intersectionLattice_even :
    (intersectionLattice negativeExceptionalFundamentalClass
      negativeExceptionalFundamentalClass_isFundamental).IsEven :=
  surface_lattice_even_iff_wu_zero.mpr surfaceWuTwo_eq_zero

end Smoothability.Kummer
