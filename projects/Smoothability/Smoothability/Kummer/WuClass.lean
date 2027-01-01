/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.WuClassCore
public import Smoothability.LinearAlgebra.IntegralLattice.StandardEven

/-! # The integral K3 presentation conditional on the original Kummer Wu class.

The actual class and geometric parity criterion live in `WuClassCore`, independently of
lattice classification. The later `K3Lattice` module supplies the proved vanishing.
-/
public section
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson
namespace Smoothability.Kummer

open TauCeti.IntegralLattice in
/-- Once the actual Wu class vanishes, the full original integral intersection lattice is
isometric to two negative E8 blocks and three hyperbolic planes. The vanishing is explicit. -/
theorem surface_k3_lattice_of_wu_zero (hw : surfaceWuTwo = 0) :
    Nonempty (TauCeti.IntegralLattice.Isometry
      (intersectionLattice negativeExceptionalFundamentalClass
        negativeExceptionalFundamentalClass_isFundamental)
      (TauCeti.IntegralLattice.e8HyperbolicLattice (-1) 2 3)) := by
  apply nonempty_isometry_e8Hyperbolic_of_rank_twentyTwo_signature_negSixteen
  · exact isUnimodular_intersectionLattice _ _
  · exact surface_lattice_even_iff_wu_zero.mpr hw
  · rw [intersectionLattice_finrank]
    exact surface_integralH2_finrank_twentyTwo
  · exact surface_negativeExceptional_signature

end Smoothability.Kummer
