import IndexTheory.Index.LocalStableOrientation
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CalibratedKernelOrientation
open Module Set Topology
variable {E F W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : E →L[ℂ] F) (C : W →L[ℝ] F) (U : Submodule ℂ F)
  (R R' : F →L[ℝ] E × W) (S S' : F →L[ℂ] E × U)
  (hR : ((D.restrictScalars ℝ).coprod C).comp R = ContinuousLinearMap.id ℝ F)
  (hR' : ((D.restrictScalars ℝ).coprod C).comp R' = ContinuousLinearMap.id ℝ F)
  (hS : (FiniteComplexStabilizer.complexAugmented U D).comp S = ContinuousLinearMap.id ℂ F)
  (hS' : (FiniteComplexStabilizer.complexAugmented U D).comp S' = ContinuousLinearMap.id ℂ F)
  {ι κ ν ω : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] [Fintype ω] [DecidableEq ω]

/-- The orientation of the literal real kernel induced from the original
real W is independent of all inverse and basis choices, with the same
finite stabilizers and explicit index convention. -/
theorem independent_choices
    (b b' : Basis ι ℝ ((D.restrictScalars ℝ).coprod C).ker)
    (u u' : Basis κ ℂ U)
    (l l' : Basis ν ℂ (FiniteComplexStabilizer.complexAugmented U D).ker)
    (w w' : Basis ω ℝ W)
    (j : (ι ⊕ (κ × Fin 2)) ≃ ((ν × Fin 2) ⊕ ω))
    (oW : Orientation ℝ W ω) :
    RealComplexStableOrientation.kernelOrientation D C U R S hR hS b u l w j oW =
      RealComplexStableOrientation.kernelOrientation D C U R' S' hR' hS' b' u' l' w' j oW := by
  unfold RealComplexStableOrientation.kernelOrientation
  rw [StableOrientationChoice.relativeOrientation_independent_rightInverses D C U
    R R' S S' hR hR' hS hS' b u l w j]
  rw [RealComplexStableOrientation.relativeOrientation_independent_bases D C U
    R' S' hR' hS' b b' u u' l l' w w' j]

/-- Actual local frames calibrated by the same complex reference and real
W orientation have positive overlap determinant. Calibration is explicit;
this does not assume arbitrary supplied frames are positive. Rank zero is
included in the determinant identity. -/
theorem calibrated_overlap_det_pos
    (b b' : Basis ι ℝ ((D.restrictScalars ℝ).coprod C).ker)
    (u u' : Basis κ ℂ U)
    (l l' : Basis ν ℂ (FiniteComplexStabilizer.complexAugmented U D).ker)
    (w w' : Basis ω ℝ W)
    (j : (ι ⊕ (κ × Fin 2)) ≃ ((ν × Fin 2) ⊕ ω))
    (oW : Orientation ℝ W ω)
    (hb : b.orientation = RealComplexStableOrientation.kernelOrientation D C U R S hR hS b u l w j oW)
    (hb' : b'.orientation = RealComplexStableOrientation.kernelOrientation D C U R' S' hR' hS' b' u' l' w' j oW) :
    0 < b.det b' := by
  apply (b.orientation_eq_iff_det_pos b').mp
  rw [hb,hb']
  exact independent_choices D C U R R' S S' hR hR' hS hS' b b' u u' l l' w w' j oW

section Family
variable {B : Type*} [TopologicalSpace B]
  (Df : B → E →L[ℂ] F) (Cf : B → W →L[ℝ] F)
  (Rf : B → F →L[ℝ] E × W) (Sf : B → F →L[ℂ] E × U)
  (hRf : ∀ x, (((Df x).restrictScalars ℝ).coprod (Cf x)).comp (Rf x) = ContinuousLinearMap.id ℝ F)
  (hSf : ∀ x, (FiniteComplexStabilizer.complexAugmented U (Df x)).comp (Sf x) = ContinuousLinearMap.id ℂ F)
  (x₀ : B)

/-- The constructed actual kernel orientation is locally represented by a
constant orientation in the genuine real split-kernel frame. This equality
uses the actual stable comparison and its complex reference frame, rather
than declaring an orientation from dimensions. -/
theorem local_section [CompleteSpace E] [CompleteSpace W] [FiniteDimensional ℂ U]
    [FiniteDimensional ℝ (((Df x₀).restrictScalars ℝ).coprod (Cf x₀)).ker]
    (hD : Continuous Df) (hC : Continuous Cf) (hr : Continuous Rf) (hs : Continuous Sf)
    (b : Basis ι ℝ (((Df x₀).restrictScalars ℝ).coprod (Cf x₀)).ker)
    (u : Basis κ ℂ U)
    (l : Basis ν ℂ (FiniteComplexStabilizer.complexAugmented U (Df x₀)).ker)
    (w : Basis ω ℝ W) (j : (ι ⊕ (κ × Fin 2)) ≃ ((ν × Fin 2) ⊕ ω))
    (oW : Orientation ℝ W ω) :
    let V := StableComparisonCoordinates.domain Df Cf U Rf Sf hRf hSf x₀
    let c : V := ⟨x₀,StableComparisonCoordinates.center_mem_domain Df Cf U Rf Sf hRf hSf x₀⟩
    let o₀ := (OrientationFactorCancellation.stableOrientationTransfer b
      (ComplexReferenceOrientation.realBasis u) (ComplexReferenceOrientation.realBasis l) w
      (StableComparisonCoordinates.equivalence Df Cf U Rf Sf hRf hSf x₀ c).toLinearEquiv j).symm oW
    ∃ N : Set V, IsOpen N ∧ c ∈ N ∧ ∀ x ∈ N,
      let k := SplitKernelFamily.kernelEquiv _ _ (hRf x₀) x.property.1
      let f := ComplexKernelFrames.kernelEquiv _ _ (hSf x₀) x.property.2
      RealComplexStableOrientation.kernelOrientation (Df x.val) (Cf x.val) U
        (Rf x.val) (Sf x.val) (hRf x.val) (hSf x.val)
        (b.map k.toLinearEquiv) u (l.map f.toLinearEquiv) w j oW =
      Orientation.map ι k.toLinearEquiv o₀ := by
  dsimp only
  obtain ⟨N,ho,hc,he⟩ := StableComparisonCoordinates.locally_constant Df Cf U Rf Sf hRf hSf x₀
    hD hC hr hs b u l w j
  refine ⟨N,ho,hc,?_⟩
  intro x hx
  let k := SplitKernelFamily.kernelEquiv _ _ (hRf x₀) x.property.1
  let f := ComplexKernelFrames.kernelEquiv _ _ (hSf x₀) x.property.2
  apply (RealComplexStableOrientation.relativeOrientation (Df x.val) (Cf x.val) U
    (Rf x.val) (Sf x.val) (hRf x.val) (hSf x.val)
    (b.map k.toLinearEquiv) u (l.map f.toLinearEquiv) w j).injective
  rw [StableComparisonCoordinates.relativeOrientation_coordinates]
  rw [he x hx]
  exact (Equiv.apply_symm_apply _ _).trans (Equiv.apply_symm_apply _ _).symm
end Family
end IndexTheory.Index.CalibratedKernelOrientation
#lint- only unusedArguments simpNF synTaut
