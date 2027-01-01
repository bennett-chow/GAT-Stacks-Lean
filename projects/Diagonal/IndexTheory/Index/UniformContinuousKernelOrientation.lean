import IndexTheory.Index.UniformKernelOrientation
import IndexTheory.Index.GlobalContinuousKernelOrientation
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.UniformContinuousKernelOrientation
open Module Set Topology
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
variable {B E F W : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : B → E →L[ℂ] F) (C : B → W →L[ℝ] F) (U : Submodule ℂ F)
  (R : B → F →L[ℝ] E × W) (S : B → F →L[ℂ] E × U)
  (hR : ∀ x, (((D x).restrictScalars ℝ).coprod (C x)).comp (R x) = ContinuousLinearMap.id ℝ F)
  (hS : ∀ x, (FiniteComplexStabilizer.complexAugmented U (D x)).comp (S x) = ContinuousLinearMap.id ℂ F)


/-- Uniform original kernel models with a genuinely continuous section of
their actual orientation cover, for every orientation of the retained W. -/
def Package [CompleteSpace E] [CompleteSpace W] : Prop :=
  ∃ hA : Continuous (fun x : B => ((D x).restrictScalars ℝ).coprod (C x)),
  ∃ m n r s : ℕ,
  ∃ b : ∀ x, Basis (Fin m) ℝ (((D x).restrictScalars ℝ).coprod (C x)).ker,
  ∃ u : Basis (Fin n) ℂ U,
  ∃ l : ∀ x, Basis (Fin r) ℂ (FiniteComplexStabilizer.complexAugmented U (D x)).ker,
  ∃ w : Basis (Fin s) ℝ W,
  ∃ j : (Fin m ⊕ (Fin n × Fin 2)) ≃ ((Fin r × Fin 2) ⊕ Fin s),
    ∀ oW : Orientation ℝ W (Fin s),
      Continuous (KernelOrientationSection.orientationSection
        (fun x : B => ((D x).restrictScalars ℝ).coprod (C x)) hA R hR
        (fun x => (b x).equivFunL.symm) (n := m) (by simp)
        (GlobalKernelOrientation.field D C U R S hR hS b u l w j oW))

theorem of_package [CompleteSpace E] [CompleteSpace W]
    (hD : Continuous D) (hC : Continuous C)
    (hp : UniformKernelOrientation.Package D C U R S hR hS) :
    Package D C U R S hR hS := by
  have hA : Continuous (fun x : B => ((D x).restrictScalars ℝ).coprod (C x)) := by
    have hd : Continuous (fun x => (D x).restrictScalars ℝ) :=
      (ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ ℝ).continuous.comp hD
    have he : (fun x : B => ((D x).restrictScalars ℝ).coprod (C x)) =
        fun x => ((D x).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ E W) +
          (C x).comp (ContinuousLinearMap.snd ℝ E W) := by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [he]
    exact (hd.clm_comp continuous_const).add (hC.clm_comp continuous_const)
  obtain ⟨m,n,r,s,b,u,l,w,j,h⟩ := hp
  refine ⟨hA,m,n,r,s,b,u,l,w,j,?_⟩
  intro oW
  exact GlobalContinuousKernelOrientation.continuous_section
    D C U R S hR hS b u l w j oW hA (h oW)
end IndexTheory.Index.UniformContinuousKernelOrientation
#lint- only unusedArguments simpNF synTaut
