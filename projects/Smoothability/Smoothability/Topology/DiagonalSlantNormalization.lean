/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.DiagonalNormalization
public import Smoothability.Topology.ModuleSlantPoint

/-! # Slant normalization of the actual diagonal class in dimension four

The canonical original diagonal class slants against the mod-two image of the original
integral fundamental class to the original constant-one cohomology class. This is the
four-dimensional simply connected mod-two case of Milnor--Stasheff, *Characteristic Classes*,
Section 11, Lemma 11.9 (pp. 126--127). Its proof uses actual point-fibre normalization and
actual singular Kronecker evaluation; no dual-basis formula is assumed.
-/

public section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The original canonical diagonal class slants to one on the actual fundamental class. -/
theorem modTwoDiagonalClass_slant_fundamentalClass (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) :
    singularModuleSlant (ZMod 2) 0 4 4 rfl (hE ▸ modTwoDiagonalClass I X)
      (integralHomologyModTwoMap X 4 u) = singularModuleOne (ZMod 2) X := by
  apply singularModuleSlant_eq_one_of_point_evaluation
  exact modTwoDiagonalClass_point_evaluation X I hE u hu

end Smoothability
