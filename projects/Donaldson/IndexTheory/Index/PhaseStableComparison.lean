import IndexTheory.Index.PhaseKernelStabilization
import IndexTheory.Index.StableKernelComparison
import IndexTheory.Index.ComplexReferenceOrientation
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.PhaseStableComparison
variable {E F W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The actual source phase fixes the original REAL stabilizing coordinate. -/
def sourcePhase (z : Circle) : (E × W) ≃L[ℝ] (E × W) :=
  ((PhaseKernelStabilization.phaseEquiv (E := E) z).restrictScalars ℝ).prodCongr
    (ContinuousLinearEquiv.refl ℝ W)

def transportedInverse (z : Circle) (R : F →L[ℝ] E × W) : F →L[ℝ] E × W :=
  (sourcePhase (E := E) (W := W) z).toContinuousLinearMap.comp
    (R.comp ((PhaseKernelStabilization.phaseEquiv (E := F) z).symm.restrictScalars ℝ).toContinuousLinearMap)

theorem transportedInverse_phase (z : Circle) (R : F →L[ℝ] E × W) (y : F) :
    transportedInverse z R ((z : ℂ) • y) = ((z : ℂ) • (R y).1,(R y).2) := by
  change sourcePhase z (R ((PhaseKernelStabilization.phaseEquiv (E := F) z).symm
    (PhaseKernelStabilization.phaseEquiv z y))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem augmented_intertwining (D : E →L[ℂ] F) (C₀ C₁ : W →L[ℝ] F) (z : Circle)
    (hC : C₁ = ((PhaseKernelStabilization.phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.comp C₀) :
    ((D.restrictScalars ℝ).coprod C₁).comp (sourcePhase (E := E) (W := W) z).toContinuousLinearMap =
      ((PhaseKernelStabilization.phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.comp
        ((D.restrictScalars ℝ).coprod C₀) := by
  apply ContinuousLinearMap.ext
  intro x
  change D ((z : ℂ) • x.1) + C₁ x.2 = (z : ℂ) • (D x.1 + C₀ x.2)
  rw [hC]
  change D ((z : ℂ) • x.1) + (z : ℂ) • C₀ x.2 = (z : ℂ) • (D x.1 + C₀ x.2)
  rw [map_smul,smul_add]

theorem transportedInverse_right (D : E →L[ℂ] F) (C₀ C₁ : W →L[ℝ] F) (z : Circle)
    (hC : C₁ = ((PhaseKernelStabilization.phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.comp C₀)
    (R : F →L[ℝ] E × W)
    (hR : ((D.restrictScalars ℝ).coprod C₀).comp R = ContinuousLinearMap.id ℝ F) :
    ((D.restrictScalars ℝ).coprod C₁).comp (transportedInverse z R) = ContinuousLinearMap.id ℝ F := by
  ext y
  let f := PhaseKernelStabilization.phaseEquiv (E := F) z
  have ht := congrArg (fun A : E × W →L[ℝ] F => A (R (f.symm y)))
    (augmented_intertwining D C₀ C₁ z hC)
  have hr := congrArg (fun A : F →L[ℝ] F => A (f.symm y)) hR
  change ((D.restrictScalars ℝ).coprod C₁) (sourcePhase z (R (f.symm y))) =
    f (((D.restrictScalars ℝ).coprod C₀) (R (f.symm y))) at ht
  change ((D.restrictScalars ℝ).coprod C₀) (R (f.symm y)) = f.symm y at hr
  change ((D.restrictScalars ℝ).coprod C₁) (sourcePhase z (R (f.symm y))) = y
  rw [ht,hr,f.apply_symm_apply]

/-- Actual phase transport on the coupled real kernel, with its inherited norm. -/
def kernelPhase (D : E →L[ℂ] F) (C₀ C₁ : W →L[ℝ] F) (z : Circle)
    (hC : C₁ = ((PhaseKernelStabilization.phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.comp C₀) :
    ((D.restrictScalars ℝ).coprod C₀).ker ≃L[ℝ] ((D.restrictScalars ℝ).coprod C₁).ker :=
  PhaseKernelStabilization.kernelTransport _ _ (sourcePhase z)
    ((PhaseKernelStabilization.phaseEquiv z).restrictScalars ℝ)
    (augmented_intertwining D C₀ C₁ z hC)

/-- Explicit components of the genuine comparison, including its W correction. -/
theorem comparison_components (D : E →L[ℂ] F) (C : W →L[ℝ] F) (U : Submodule ℂ F)
    (R : F →L[ℝ] E × W) (S : F →L[ℂ] E × U)
    (hR : ((D.restrictScalars ℝ).coprod C).comp R = ContinuousLinearMap.id ℝ F)
    (hS : (FiniteComplexStabilizer.complexAugmented U D).comp S = ContinuousLinearMap.id ℂ F)
    (x : ((D.restrictScalars ℝ).coprod C).ker × U) :
    (((StableKernelComparison.realComplexEquivalence D C U R S hR hS x).1).val,
      (StableKernelComparison.realComplexEquivalence D C U R S hR hS x).2) =
      ((x.1.val.1-(R x.2.val).1 + (S (C (x.1.val.2-(R x.2.val).2))).1,
        x.2+(S (C (x.1.val.2-(R x.2.val).2))).2),x.1.val.2-(R x.2.val).2) := rfl

/-- The exact genuine comparison commutes with physical phase. The same U
is invariant because it is complex; original real W is fixed, and its full
nontrivial correction is retained. The transported real inverse is constructed. -/
theorem comparison_natural (D : E →L[ℂ] F) (C₀ C₁ : W →L[ℝ] F) (z : Circle)
    (hC : C₁ = ((PhaseKernelStabilization.phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.comp C₀)
    (U : Submodule ℂ F) (R : F →L[ℝ] E × W) (S : F →L[ℂ] E × U)
    (hR : ((D.restrictScalars ℝ).coprod C₀).comp R = ContinuousLinearMap.id ℝ F)
    (hS : (FiniteComplexStabilizer.complexAugmented U D).comp S = ContinuousLinearMap.id ℂ F)
    (x : ((D.restrictScalars ℝ).coprod C₀).ker × U) :
    StableKernelComparison.realComplexEquivalence D C₁ U (transportedInverse z R) S
      (transportedInverse_right D C₀ C₁ z hC R hR) hS
      (kernelPhase D C₀ C₁ z hC x.1,(z : ℂ) • x.2) =
      ((z : ℂ) • (StableKernelComparison.realComplexEquivalence D C₀ U R S hR hS x).1,
        (StableKernelComparison.realComplexEquivalence D C₀ U R S hR hS x).2) := by
  apply Prod.ext
  · apply Subtype.ext
    have hc (w : W) : C₁ w = (z : ℂ) • C₀ w := congrArg (fun A : W →L[ℝ] F => A w) hC
    change ((z : ℂ) • x.1.val.1 -
        (transportedInverse z R ((z : ℂ) • x.2.val)).1 +
        (S (C₁ (x.1.val.2-(transportedInverse z R ((z : ℂ) • x.2.val)).2))).1,
      (z : ℂ) • x.2 + (S (C₁ (x.1.val.2-(transportedInverse z R ((z : ℂ) • x.2.val)).2))).2) =
      ((z : ℂ) • (x.1.val.1-(R x.2.val).1 + (S (C₀ (x.1.val.2-(R x.2.val).2))).1),
        (z : ℂ) • (x.2+(S (C₀ (x.1.val.2-(R x.2.val).2))).2))
    rw [transportedInverse_phase,hc,map_smul]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_sub]
  · change x.1.val.2-(transportedInverse z R ((z : ℂ) • x.2.val)).2 = x.1.val.2-(R x.2.val).2
    rw [transportedInverse_phase]

end IndexTheory.Index.PhaseStableComparison
#lint- only unusedArguments simpNF synTaut
