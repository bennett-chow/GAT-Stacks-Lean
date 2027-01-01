import IndexTheory.Index.CurvaturePhaseDictionary
import IndexTheory.Index.PhaseRelativeOrientation
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CurvaturePhaseOrientation
open Module
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Actual pointwise phase preservation of the determinant-cancelled
relative orientation, on the SAME genuine complex Dirac and original real
curvature coupling. This is not a construction of a global family orientation. -/
def Package (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0}) : Prop :=
  letI := a
  ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
    D (z • x).val = D x.val ∧
    ∀ (T3 : Z →L[ℝ] P) (W : Submodule ℝ Z),
      let C₀ := CurvatureCoefficient.coupling G T3 W x.val
      let C₁ := CurvatureCoefficient.coupling G T3 W (z • x).val
      ∃ e : (((D x.val).restrictScalars ℝ).coprod C₀).ker ≃L[ℝ]
          (((D x.val).restrictScalars ℝ).coprod C₁).ker,
        (∀ v, (e v).val = ((z : ℂ) • v.val.1,v.val.2)) ∧
        ∀ (U : Submodule ℂ F) (R R₁ : F →L[ℝ] E × W) (S S₁ : F →L[ℂ] E × U)
          (hR : (((D x.val).restrictScalars ℝ).coprod C₀).comp R = ContinuousLinearMap.id ℝ F)
          (hR₁ : (((D x.val).restrictScalars ℝ).coprod C₁).comp R₁ = ContinuousLinearMap.id ℝ F)
          (hS : (FiniteComplexStabilizer.complexAugmented U (D x.val)).comp S = ContinuousLinearMap.id ℂ F)
          (hS₁ : (FiniteComplexStabilizer.complexAugmented U (D x.val)).comp S₁ = ContinuousLinearMap.id ℂ F)
          (m n r s : ℕ)
          (b : Basis (Fin m) ℝ (((D x.val).restrictScalars ℝ).coprod C₀).ker)
          (uB : Basis (Fin n) ℂ U)
          (lB : Basis (Fin r) ℂ (FiniteComplexStabilizer.complexAugmented U (D x.val)).ker)
          (w : Basis (Fin s) ℝ W)
          (j : (Fin m ⊕ (Fin n × Fin 2)) ≃ ((Fin r × Fin 2) ⊕ Fin s))
          (o : Orientation ℝ (((D x.val).restrictScalars ℝ).coprod C₀).ker (Fin m)),
          RealComplexStableOrientation.relativeOrientation (D x.val) C₁ U R₁ S₁ hR₁ hS₁
            (b.map e.toLinearEquiv) uB lB w j (Orientation.map (Fin m) e.toLinearEquiv o) =
          RealComplexStableOrientation.relativeOrientation (D x.val) C₀ U R S hR hS
            b uB lB w j o

theorem of_dictionary (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (hp : CurvaturePhaseDictionary.Package (Z := Z) G D u a) :
    Package (Z := Z) G D u a := by
  let := a
  intro z x
  obtain ⟨hD,_,hC⟩ := hp z x
  refine ⟨hD,?_⟩
  intro T3 W
  let C₀ := CurvatureCoefficient.coupling G T3 W x.val
  let C₁ := CurvatureCoefficient.coupling G T3 W (z • x).val
  have hc : C₁ = ((PhaseKernelStabilization.phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.comp C₀ := hC T3 W
  refine ⟨PhaseStableComparison.kernelPhase (D x.val) C₀ C₁ z hc,fun _ => rfl,?_⟩
  intro U R R₁ S S₁ hR hR₁ hS hS₁ m n r s b uB lB w j o
  exact PhaseRelativeOrientation.relativeOrientation_phase_independent
    (D x.val) C₀ C₁ z hc U R R₁ S S₁ hR hR₁ hS hS₁ b uB lB w j o
end IndexTheory.Index.CurvaturePhaseOrientation
#lint- only unusedArguments simpNF synTaut
