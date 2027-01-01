/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentChiralDiracFredholm
public import Smoothability.LinearAlgebra.QuaternionicCokernel

/-! # Even complex indices of the original actual chiral Dirac operators -/
public section
noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)

/-- Both the actual complex kernel and the actual quotient cokernel have even
dimension, by the descended original quaternionic symmetries and proved Fredholmness. -/
theorem even_kernel_and_cokernel_positiveSpinorH1Dirac :
    Even (Module.finrank ℂ s.positiveSpinorH1Dirac.ker) ∧
      Even (Module.finrank ℂ
        (s.spinorL2NegativeSubspace ⧸ s.positiveSpinorH1Dirac.range)) := by
  let _ := s.isFredholm_positiveSpinorH1Dirac.finite_ker
  let _ := s.isFredholm_positiveSpinorH1Dirac.finite_coker
  constructor
  · exact even_finrank_ker_of_conjugateLinear_intertwining
      s.positiveSpinorH1Dirac.toLinearMap s.positiveSpinorH1Quaternionic.toLinearMap
      s.negativeSpinorL2Quaternionic.toLinearMap s.positiveSpinorH1Dirac_quaternionic
      s.positiveSpinorH1Quaternionic_sq
  · exact even_finrank_coker_of_conjugateLinear_intertwining
      s.positiveSpinorH1Dirac.toLinearMap s.positiveSpinorH1Quaternionic.toLinearMap
      s.negativeSpinorL2Quaternionic.toLinearMap s.positiveSpinorH1Dirac_quaternionic
      s.negativeSpinorL2Quaternionic_sq

/-- The complex Fredholm index of the SAME original positive chiral Dirac operator
is even. No signature identity or numerical index theorem is assumed. -/
theorem even_index_positiveSpinorH1Dirac : Even s.positiveSpinorH1Dirac.index := by
  rw [ContinuousLinearMap.index_eq_finrank_sub]
  exact ((Int.even_coe_nat _).mpr
    s.even_kernel_and_cokernel_positiveSpinorH1Dirac.1).sub
      ((Int.even_coe_nat _).mpr s.even_kernel_and_cokernel_positiveSpinorH1Dirac.2)

/-- Both the actual complex kernel and the actual quotient cokernel have even
dimension, by the descended original quaternionic symmetries and proved Fredholmness. -/
theorem even_kernel_and_cokernel_negativeSpinorH1Dirac :
    Even (Module.finrank ℂ s.negativeSpinorH1Dirac.ker) ∧
      Even (Module.finrank ℂ
        (s.spinorL2PositiveSubspace ⧸ s.negativeSpinorH1Dirac.range)) := by
  let _ := s.isFredholm_negativeSpinorH1Dirac.finite_ker
  let _ := s.isFredholm_negativeSpinorH1Dirac.finite_coker
  constructor
  · exact even_finrank_ker_of_conjugateLinear_intertwining
      s.negativeSpinorH1Dirac.toLinearMap s.negativeSpinorH1Quaternionic.toLinearMap
      s.positiveSpinorL2Quaternionic.toLinearMap s.negativeSpinorH1Dirac_quaternionic
      s.negativeSpinorH1Quaternionic_sq
  · exact even_finrank_coker_of_conjugateLinear_intertwining
      s.negativeSpinorH1Dirac.toLinearMap s.negativeSpinorH1Quaternionic.toLinearMap
      s.positiveSpinorL2Quaternionic.toLinearMap s.negativeSpinorH1Dirac_quaternionic
      s.positiveSpinorL2Quaternionic_sq

/-- The complex Fredholm index of the SAME original negative chiral Dirac operator
is even. No signature identity or numerical index theorem is assumed. -/
theorem even_index_negativeSpinorH1Dirac : Even s.negativeSpinorH1Dirac.index := by
  rw [ContinuousLinearMap.index_eq_finrank_sub]
  exact ((Int.even_coe_nat _).mpr
    s.even_kernel_and_cokernel_negativeSpinorH1Dirac.1).sub
      ((Int.even_coe_nat _).mpr s.even_kernel_and_cokernel_negativeSpinorH1Dirac.2)

end Smoothability.TangentSpinLift
