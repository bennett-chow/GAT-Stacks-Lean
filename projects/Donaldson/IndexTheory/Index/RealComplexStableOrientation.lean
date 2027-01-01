import IndexTheory.Index.OrientationFactorCancellation
import IndexTheory.Index.StableKernelComparison
import IndexTheory.Index.ComplexReferenceOrientation
import Mathlib.Tactic.Linter

/-! Relative orientation from the actual stable kernel comparison. Both
complex factors are given their genuine complex orientations. The remaining
real stabilizer is retained, and the finite index reindexing is explicit. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RealComplexStableOrientation
open Module
variable {E F W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (D : E →L[ℂ] F) (C : W →L[ℝ] F) (U : Submodule ℂ F)
  (R : F →L[ℝ] E × W) (S : F →L[ℂ] E × U)
  (hR : ((D.restrictScalars ℝ).coprod C).comp R = ContinuousLinearMap.id ℝ F)
  (hS : (FiniteComplexStabilizer.complexAugmented U D).comp S = ContinuousLinearMap.id ℂ F)
  {ι κ ν ω : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] [Fintype ω] [DecidableEq ω]

include hR hS in
/-- The actual stable kernel equivalence proves finite dimensionality for
an arbitrary finite REAL stabilizing map C, even when C is noninjective.
The proof retains the actual finite reference factors. -/
theorem finiteDimensional_kernel [FiniteDimensional ℝ W] [FiniteDimensional ℂ U]
    [FiniteDimensional ℂ (FiniteComplexStabilizer.complexAugmented U D).ker] :
    FiniteDimensional ℝ ((D.restrictScalars ℝ).coprod C).ker := by
  let : FiniteDimensional ℝ U := FiniteDimensional.trans ℝ ℂ U
  let : FiniteDimensional ℝ (FiniteComplexStabilizer.complexAugmented U D).ker :=
    FiniteDimensional.trans ℝ ℂ _
  let e := StableKernelComparison.realComplexEquivalence D C U R S hR hS
  let : FiniteDimensional ℝ (((D.restrictScalars ℝ).coprod C).ker × U) :=
    e.symm.finiteDimensional
  exact Module.Finite.of_injective
    (LinearMap.inl ℝ ((D.restrictScalars ℝ).coprod C).ker U) (by
      intro x y h
      exact congrArg Prod.fst h)

/-- This is the actual determinant-orientation bijection induced by the
original real and complex stabilizations, with their actual bounded right
inverses. It includes rank zero, and never treats W as complex. -/
def relativeOrientation
    (b : Basis ι ℝ ((D.restrictScalars ℝ).coprod C).ker)
    (u : Basis κ ℂ U)
    (l : Basis ν ℂ (FiniteComplexStabilizer.complexAugmented U D).ker)
    (w : Basis ω ℝ W)
    (j : (ι ⊕ (κ × Fin 2)) ≃ ((ν × Fin 2) ⊕ ω)) :
    Orientation ℝ ((D.restrictScalars ℝ).coprod C).ker ι ≃ Orientation ℝ W ω :=
  OrientationFactorCancellation.stableOrientationTransfer
    b (ComplexReferenceOrientation.realBasis u)
    (ComplexReferenceOrientation.realBasis l) w
    (StableKernelComparison.realComplexEquivalence D C U R S hR hS).toLinearEquiv j

/-- All four basis choices disappear: the real ones cancel on actual
determinant lines; the complex ones determine the same calibrated positive
orientations. The same actual comparison and index convention are retained. -/
theorem relativeOrientation_independent_bases
    (b b' : Basis ι ℝ ((D.restrictScalars ℝ).coprod C).ker)
    (u u' : Basis κ ℂ U)
    (l l' : Basis ν ℂ (FiniteComplexStabilizer.complexAugmented U D).ker)
    (w w' : Basis ω ℝ W)
    (j : (ι ⊕ (κ × Fin 2)) ≃ ((ν × Fin 2) ⊕ ω)) :
    relativeOrientation D C U R S hR hS b u l w j =
      relativeOrientation D C U R S hR hS b' u' l' w' j := by
  unfold relativeOrientation
  rw [OrientationFactorCancellation.stableOrientationTransfer_independent_retained b b'
    (ComplexReferenceOrientation.realBasis u) (ComplexReferenceOrientation.realBasis l) w w']
  exact OrientationFactorCancellation.stableOrientationTransfer_independent_oriented
    b' (ComplexReferenceOrientation.realBasis u) (ComplexReferenceOrientation.realBasis u')
    (ComplexReferenceOrientation.realBasis l) (ComplexReferenceOrientation.realBasis l') w'
    (StableKernelComparison.realComplexEquivalence D C U R S hR hS).toLinearEquiv j
    (ComplexReferenceOrientation.orientation_independent u u')
    (ComplexReferenceOrientation.orientation_independent l l')

/-- Choosing an orientation of the original real W gives an orientation of
the actual stabilized Dirac kernel. The map is the inverse of the genuine
relative orientation bijection, with no orientation factor suppressed. -/
def kernelOrientation
    (b : Basis ι ℝ ((D.restrictScalars ℝ).coprod C).ker)
    (u : Basis κ ℂ U)
    (l : Basis ν ℂ (FiniteComplexStabilizer.complexAugmented U D).ker)
    (w : Basis ω ℝ W)
    (j : (ι ⊕ (κ × Fin 2)) ≃ ((ν × Fin 2) ⊕ ω))
    (oW : Orientation ℝ W ω) : Orientation ℝ ((D.restrictScalars ℝ).coprod C).ker ι :=
  (relativeOrientation D C U R S hR hS b u l w j).symm oW

theorem kernelOrientation_independent_bases
    (b b' : Basis ι ℝ ((D.restrictScalars ℝ).coprod C).ker)
    (u u' : Basis κ ℂ U)
    (l l' : Basis ν ℂ (FiniteComplexStabilizer.complexAugmented U D).ker)
    (w w' : Basis ω ℝ W)
    (j : (ι ⊕ (κ × Fin 2)) ≃ ((ν × Fin 2) ⊕ ω))
    (oW : Orientation ℝ W ω) :
    kernelOrientation D C U R S hR hS b u l w j oW =
      kernelOrientation D C U R S hR hS b' u' l' w' j oW := by
  unfold kernelOrientation
  rw [relativeOrientation_independent_bases D C U R S hR hS b b' u u' l l' w w' j]

end IndexTheory.Index.RealComplexStableOrientation
#lint- only unusedArguments simpNF synTaut
