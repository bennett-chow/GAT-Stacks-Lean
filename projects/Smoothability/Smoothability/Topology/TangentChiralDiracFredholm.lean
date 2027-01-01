/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorChiralOperators
public import Smoothability.LinearAlgebra.RestrictedKernel
public import Smoothability.Topology.TangentSpinorDiracFredholm

/-! # Fredholmness of the actual original chiral Dirac operators -/
public section
noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (s : TangentSpinLift I M)

/-- Opposite projection induces a map from the literal full cokernel to the
literal chiral cokernel; its well-definedness uses the actual Dirac exchange square. -/
@[expose] def fullDiracCokerToPositiveCoker :
    (s.SpinorL2 ⧸ s.spinorH1Dirac.range) →ₗ[ℂ]
      (s.spinorL2NegativeSubspace ⧸ s.positiveSpinorH1Dirac.range) :=
  s.spinorH1Dirac.range.liftQ
    (s.positiveSpinorH1Dirac.range.mkQ.comp s.spinorL2NegativeProjection.toLinearMap)
    (by
      rintro _ ⟨u, rfl⟩
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨s.spinorH1PositiveProjection u, s.positiveSpinorH1Dirac_projection u⟩)

/-- Every actual chiral cokernel class comes from the full original cokernel. -/
theorem fullDiracCokerToPositiveCoker_surjective :
    Function.Surjective s.fullDiracCokerToPositiveCoker := by
  intro z
  obtain ⟨v, rfl⟩ := s.positiveSpinorH1Dirac.range.mkQ_surjective z
  refine ⟨s.spinorH1Dirac.range.mkQ (v : s.SpinorL2), ?_⟩
  change s.positiveSpinorH1Dirac.range.mkQ
    (s.spinorL2NegativeProjection (v : s.SpinorL2)) = _
  rw [s.spinorL2NegativeProjection_subtype]

/-- Opposite projection induces a map from the literal full cokernel to the
literal chiral cokernel; its well-definedness uses the actual Dirac exchange square. -/
@[expose] def fullDiracCokerToNegativeCoker :
    (s.SpinorL2 ⧸ s.spinorH1Dirac.range) →ₗ[ℂ]
      (s.spinorL2PositiveSubspace ⧸ s.negativeSpinorH1Dirac.range) :=
  s.spinorH1Dirac.range.liftQ
    (s.negativeSpinorH1Dirac.range.mkQ.comp s.spinorL2PositiveProjection.toLinearMap)
    (by
      rintro _ ⟨u, rfl⟩
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨s.spinorH1NegativeProjection u, s.negativeSpinorH1Dirac_projection u⟩)

/-- Every actual chiral cokernel class comes from the full original cokernel. -/
theorem fullDiracCokerToNegativeCoker_surjective :
    Function.Surjective s.fullDiracCokerToNegativeCoker := by
  intro z
  obtain ⟨v, rfl⟩ := s.negativeSpinorH1Dirac.range.mkQ_surjective z
  refine ⟨s.spinorH1Dirac.range.mkQ (v : s.SpinorL2), ?_⟩
  change s.negativeSpinorH1Dirac.range.mkQ
    (s.spinorL2PositiveProjection (v : s.SpinorL2)) = _
  rw [s.spinorL2PositiveProjection_subtype]

variable [T2Space M] [BoundarylessManifold I M]

/-- Fredholmness of the SAME original positive chiral Dirac operator is derived
from full Fredholmness and the actual splitting, with no analytic premise added. -/
theorem isFredholm_positiveSpinorH1Dirac :
    ContinuousLinearMap.IsFredholm s.positiveSpinorH1Dirac := by
  let _ : FiniteDimensional ℂ s.spinorH1Dirac.ker := s.isFredholm_spinorH1Dirac.finite_ker
  let _ : FiniteDimensional ℂ (s.SpinorL2 ⧸ s.spinorH1Dirac.range) :=
    s.isFredholm_spinorH1Dirac.finite_coker
  exact ContinuousLinearMap.IsFredholm.of_finite_ker_coker s.positiveSpinorH1Dirac
    (finiteDimensional_ker_of_injective_intertwining
      s.positiveSpinorH1Dirac.toLinearMap s.spinorH1Dirac.toLinearMap
      s.spinorH1PositiveSubspace.subtype s.spinorL2NegativeSubspace.subtype
      Subtype.val_injective (fun u => (s.positiveSpinorH1Dirac_apply u).symm))
    (FiniteDimensional.of_surjective s.fullDiracCokerToPositiveCoker
      s.fullDiracCokerToPositiveCoker_surjective)

/-- Fredholmness of the SAME original negative chiral Dirac operator is derived
from full Fredholmness and the actual splitting, with no analytic premise added. -/
theorem isFredholm_negativeSpinorH1Dirac :
    ContinuousLinearMap.IsFredholm s.negativeSpinorH1Dirac := by
  let _ : FiniteDimensional ℂ s.spinorH1Dirac.ker := s.isFredholm_spinorH1Dirac.finite_ker
  let _ : FiniteDimensional ℂ (s.SpinorL2 ⧸ s.spinorH1Dirac.range) :=
    s.isFredholm_spinorH1Dirac.finite_coker
  exact ContinuousLinearMap.IsFredholm.of_finite_ker_coker s.negativeSpinorH1Dirac
    (finiteDimensional_ker_of_injective_intertwining
      s.negativeSpinorH1Dirac.toLinearMap s.spinorH1Dirac.toLinearMap
      s.spinorH1NegativeSubspace.subtype s.spinorL2PositiveSubspace.subtype
      Subtype.val_injective (fun u => (s.negativeSpinorH1Dirac_apply u).symm))
    (FiniteDimensional.of_surjective s.fullDiracCokerToNegativeCoker
      s.fullDiracCokerToNegativeCoker_surjective)

end Smoothability.TangentSpinLift
