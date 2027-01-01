import IndexTheory.Index.PhaseStableComparison
import IndexTheory.Index.OrientationTransferNaturality
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.PhaseRelativeOrientation
open Module
variable {E F W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ι κ ν ω : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] [Fintype ω] [DecidableEq ω]

/-- Actual phase transport preserves the relative orientation obtained by
determinant cancellation. Both complex factors carry their calibrated complex
orientations, original real W is retained, and the finite index bijection j
is explicit. The result includes zero-dimensional factors. -/
theorem relativeOrientation_phase
    (D : E →L[ℂ] F) (C₀ C₁ : W →L[ℝ] F) (z : Circle)
    (hC : C₁ = ((PhaseKernelStabilization.phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.comp C₀)
    (U : Submodule ℂ F) (R : F →L[ℝ] E × W) (S : F →L[ℂ] E × U)
    (hR : ((D.restrictScalars ℝ).coprod C₀).comp R = ContinuousLinearMap.id ℝ F)
    (hS : (FiniteComplexStabilizer.complexAugmented U D).comp S = ContinuousLinearMap.id ℂ F)
    (b : Basis ι ℝ ((D.restrictScalars ℝ).coprod C₀).ker)
    (u : Basis κ ℂ U) (l : Basis ν ℂ (FiniteComplexStabilizer.complexAugmented U D).ker)
    (w : Basis ω ℝ W) (j : (ι ⊕ (κ × Fin 2)) ≃ ((ν × Fin 2) ⊕ ω))
    (o : Orientation ℝ ((D.restrictScalars ℝ).coprod C₀).ker ι) :
    RealComplexStableOrientation.relativeOrientation D C₁ U
      (PhaseStableComparison.transportedInverse z R) S
      (PhaseStableComparison.transportedInverse_right D C₀ C₁ z hC R hR) hS
      (b.map (PhaseStableComparison.kernelPhase D C₀ C₁ z hC).toLinearEquiv) u l w j
      (Orientation.map ι (PhaseStableComparison.kernelPhase D C₀ C₁ z hC).toLinearEquiv o) =
    RealComplexStableOrientation.relativeOrientation D C₀ U R S hR hS b u l w j o := by
  let k := (PhaseStableComparison.kernelPhase D C₀ C₁ z hC).toLinearEquiv
  let f := ((PhaseKernelStabilization.phaseEquiv (E := U) z).restrictScalars ℝ).toLinearEquiv
  let g := ((PhaseKernelStabilization.phaseEquiv
    (E := (FiniteComplexStabilizer.complexAugmented U D).ker) z).restrictScalars ℝ).toLinearEquiv
  let e := (StableKernelComparison.realComplexEquivalence D C₀ U R S hR hS).toLinearEquiv
  let e' := (StableKernelComparison.realComplexEquivalence D C₁ U
    (PhaseStableComparison.transportedInverse z R) S
    (PhaseStableComparison.transportedInverse_right D C₀ C₁ z hC R hR) hS).toLinearEquiv
  have hf : 0 < f.toLinearMap.det :=
    ComplexReferenceOrientation.det_realification_pos (PhaseKernelStabilization.phaseEquiv (E := U) z).toLinearEquiv
  have hg : 0 < g.toLinearMap.det :=
    ComplexReferenceOrientation.det_realification_pos (PhaseKernelStabilization.phaseEquiv
      (E := (FiniteComplexStabilizer.complexAugmented U D).ker) z).toLinearEquiv
  have hsquare : (k.prodCongr f).trans e' = e.trans (g.prodCongr (LinearEquiv.refl ℝ W)) := by
    apply LinearEquiv.ext
    intro v
    exact PhaseStableComparison.comparison_natural D C₀ C₁ z hC U R S hR hS v
  exact OrientationTransferNaturality.transfer_natural b
    (ComplexReferenceOrientation.realBasis u) (ComplexReferenceOrientation.realBasis l) w
    k e e' j (OrientationTransferNaturality.square_orientation b
      (ComplexReferenceOrientation.realBasis u) (ComplexReferenceOrientation.realBasis l) w
      k f g e e' hf hg hsquare) o

/-- The relative-orientation identity is independent of the actual bounded
right inverses chosen at the second orbit point. It therefore applies to
independently constructed local inverse families, without assuming equivariance
of those choices. -/
theorem relativeOrientation_phase_independent
    (D : E →L[ℂ] F) (C₀ C₁ : W →L[ℝ] F) (z : Circle)
    (hC : C₁ = ((PhaseKernelStabilization.phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.comp C₀)
    (U : Submodule ℂ F) (R R₁ : F →L[ℝ] E × W) (S S₁ : F →L[ℂ] E × U)
    (hR : ((D.restrictScalars ℝ).coprod C₀).comp R = ContinuousLinearMap.id ℝ F)
    (hR₁ : ((D.restrictScalars ℝ).coprod C₁).comp R₁ = ContinuousLinearMap.id ℝ F)
    (hS : (FiniteComplexStabilizer.complexAugmented U D).comp S = ContinuousLinearMap.id ℂ F)
    (hS₁ : (FiniteComplexStabilizer.complexAugmented U D).comp S₁ = ContinuousLinearMap.id ℂ F)
    (b : Basis ι ℝ ((D.restrictScalars ℝ).coprod C₀).ker)
    (u : Basis κ ℂ U) (l : Basis ν ℂ (FiniteComplexStabilizer.complexAugmented U D).ker)
    (w : Basis ω ℝ W) (j : (ι ⊕ (κ × Fin 2)) ≃ ((ν × Fin 2) ⊕ ω))
    (o : Orientation ℝ ((D.restrictScalars ℝ).coprod C₀).ker ι) :
    RealComplexStableOrientation.relativeOrientation D C₁ U R₁ S₁ hR₁ hS₁
      (b.map (PhaseStableComparison.kernelPhase D C₀ C₁ z hC).toLinearEquiv) u l w j
      (Orientation.map ι (PhaseStableComparison.kernelPhase D C₀ C₁ z hC).toLinearEquiv o) =
    RealComplexStableOrientation.relativeOrientation D C₀ U R S hR hS b u l w j o := by
  rw [← StableOrientationChoice.relativeOrientation_independent_rightInverses D C₁ U
    (PhaseStableComparison.transportedInverse z R) R₁ S S₁
    (PhaseStableComparison.transportedInverse_right D C₀ C₁ z hC R hR) hR₁ hS hS₁]
  exact relativeOrientation_phase D C₀ C₁ z hC U R S hR hS b u l w j o
end IndexTheory.Index.PhaseRelativeOrientation
#lint- only unusedArguments simpNF synTaut
