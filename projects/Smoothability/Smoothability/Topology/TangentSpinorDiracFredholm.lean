/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorDiracWeakKernel
public import Smoothability.Topology.TangentSpinorH1KernelRange
public import Smoothability.Topology.TangentSpinorH1Faithful
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-! # Actual cokernel identification and Fredholmness of the original full Dirac operator -/
public section
noncomputable section
open Bundle TauCeti Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)

/-- The original H1-to-L2 inclusion takes the actual Dirac kernel into the
orthogonal complement of the actual range, by original completed Green. -/
@[expose] def spinorH1KernelToRangeOrthogonal :
    s.spinorH1Dirac.ker →ₗ[ℂ] s.spinorH1Dirac.rangeᗮ :=
  (s.spinorH1ToL2.toLinearMap.comp s.spinorH1Dirac.ker.subtype).codRestrict
    s.spinorH1Dirac.rangeᗮ (by
      intro v y hy
      obtain ⟨u, rfl⟩ := hy
      change inner ℂ (s.spinorH1Dirac u) (s.spinorH1ToL2 (v : s.SpinorH1)) = 0
      rw [s.spinorH1Dirac_green,
        show s.spinorH1Dirac (v : s.SpinorH1) = 0 from v.property, inner_zero_right])

/-- Genuine weak-kernel reconstruction makes the original inclusion an
equivalence from the actual kernel to the actual range orthogonal complement. -/
@[expose] def spinorH1KernelEquivRangeOrthogonal :
    s.spinorH1Dirac.ker ≃ₗ[ℂ] s.spinorH1Dirac.rangeᗮ :=
  LinearEquiv.ofBijective s.spinorH1KernelToRangeOrthogonal (by
    constructor
    · intro v w hvw
      apply Subtype.ext
      exact s.spinorH1ToL2_injective (congrArg Subtype.val hvw)
    · intro y
      obtain ⟨u, hu, hDu⟩ := s.exists_spinorH1_kernel_preimage_of_native_annihilator y
        (fun ψ => y.property (s.spinorH1Dirac (s.spinorH1Embedding ψ))
          ⟨s.spinorH1Embedding ψ, rfl⟩)
      exact ⟨⟨u, hDu⟩, Subtype.ext hu⟩)

/-- The underlying kernel-to-orthogonal map is exactly the old inclusion J. -/
theorem spinorH1KernelEquivRangeOrthogonal_apply (u : s.spinorH1Dirac.ker) :
    (s.spinorH1KernelEquivRangeOrthogonal u : s.SpinorL2) =
      s.spinorH1ToL2 (u : s.SpinorH1) := rfl

/-- The ORIGINAL operator cokernel is isomorphic to its actual kernel. -/
def spinorH1DiracCokerEquivKernel :
    (s.SpinorL2 ⧸ s.spinorH1Dirac.range) ≃ₗ[ℂ] s.spinorH1Dirac.ker := by
  let _ : CompleteSpace s.spinorH1Dirac.range :=
    s.finiteDimensional_ker_and_isClosed_range_spinorH1Dirac.2.completeSpace_coe
  exact s.spinorH1Dirac.range.quotientEquivOrthogonal.toLinearEquiv.trans
    s.spinorH1KernelEquivRangeOrthogonal.symm

/-- The original full Dirac map between its existing H1 and L2 completions
is Fredholm. No cokernel, parametrix or numerical index theorem is assumed. -/
theorem isFredholm_spinorH1Dirac : ContinuousLinearMap.IsFredholm s.spinorH1Dirac := by
  let hker := s.finiteDimensional_ker_and_isClosed_range_spinorH1Dirac.1
  let _ : FiniteDimensional ℂ s.spinorH1Dirac.ker := hker
  have hcoker : FiniteDimensional ℂ (s.SpinorL2 ⧸ s.spinorH1Dirac.range) :=
    s.spinorH1DiracCokerEquivKernel.symm.finiteDimensional
  exact ContinuousLinearMap.IsFredholm.of_finite_ker_coker s.spinorH1Dirac hker hcoker

/-- The FULL operator has index zero by its actual kernel/cokernel comparison.
This does not give the chiral index or any signature identity. -/
theorem index_spinorH1Dirac_eq_zero : s.spinorH1Dirac.index = 0 := by
  rw [ContinuousLinearMap.index_eq_finrank_sub, s.spinorH1DiracCokerEquivKernel.finrank_eq,
    sub_self]

end Smoothability.TangentSpinLift
