import IndexTheory.Index.FixedRetainedBoundaryChart
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RetainedCircleInvariants
open Set Metric Topology
open SplitSubmersionLevelSet EquivariantImplicitGraph
variable {A E F : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual weight-one action agrees with the original zero-shift action. -/
theorem shift_zero_eq
    (U : Circle →* (A × E) ≃ₗᵢ[ℝ] (A × E))
    (hU : ∀ (z : Circle) x, U z x=(x.1,(z : ℂ) • x.2))
    (z : Circle) (x : A × E) : UniversalCircle4.shiftCircle (0:E) z x=U z x := by
  rw [hU]
  change (x.1,(z : ℂ) • (0+x.2)-0)=(x.1,(z : ℂ) • x.2)
  simp only [zero_add,sub_zero]

/-- Both boundary-chart invariances follow from the actual equivariant
linearization and the SAME right inverse used by the retained graph. -/
theorem actual_invariants
    (f : A × E → F) (hd : DifferentiableAt ℝ f 0) (R : F →L[ℝ] A × E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* (A × E) ≃ₗᵢ[ℝ] (A × E)) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (hU : ∀ (z : Circle) x, U z x=(x.1,(z : ℂ) • x.2))
    (heq : ∀ z x, f (U z x)=V z (f x))
    (hReq : ∀ z y, R (V z y)=U z (R y)) :
    (∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0) ∧
    (∀ (z : Circle) x,
      ‖kernelProjection (fderiv ℝ f 0) R hR (UniversalCircle4.shiftCircle (0:E) z x)‖=
        ‖kernelProjection (fderiv ℝ f 0) R hR x‖) := by
  refine ⟨?_,?_⟩
  · intro z x
    rw [shift_zero_eq U hU,heq]
    exact map_eq_zero_iff (V z) (V z).injective
  · intro z x
    rw [shift_zero_eq U hU]
    have hD := fderiv_equivariant_at_zero hd U V heq
    rw [kernelProjection_equivariant (fderiv ℝ f 0) R hR U V hD hReq,
      (kernelAction (fderiv ℝ f 0) U V hD z).norm_map]
end IndexTheory.Index.RetainedCircleInvariants
#lint- only unusedArguments simpNF synTaut
