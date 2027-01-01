import IndexTheory.Index.GlobalKernelOrientation
import IndexTheory.Index.KernelOrientationSection
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.GlobalContinuousKernelOrientation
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
  {m n r s : ℕ}
  (b : ∀ x, Basis (Fin m) ℝ (((D x).restrictScalars ℝ).coprod (C x)).ker)
  (u : Basis (Fin n) ℂ U)
  (l : ∀ x, Basis (Fin r) ℂ (FiniteComplexStabilizer.complexAugmented U (D x)).ker)
  (w : Basis (Fin s) ℝ W) (j : ((Fin m) ⊕ ((Fin n) × Fin 2)) ≃ (((Fin r) × Fin 2) ⊕ (Fin s)))
  (oW : Orientation ℝ W (Fin s))


/-- The actual local constant-ray formulas produce a continuous section of
an actual orientation cover of the original coupled kernel family. The
arbitrary global inverses and bases are not assumed continuous. -/
theorem continuous_section [CompleteSpace E] [CompleteSpace W]
    (hA : Continuous (fun x : B => ((D x).restrictScalars ℝ).coprod (C x)))
    (hloc : GlobalKernelOrientation.LocallyFramed D C U R S hR hS b u l w j oW) :
    Continuous (KernelOrientationSection.orientationSection
      (fun x : B => ((D x).restrictScalars ℝ).coprod (C x)) hA R hR
      (fun x => (b x).equivFunL.symm) (n := m) (by simp)
      (GlobalKernelOrientation.field D C U R S hR hS b u l w j oW)) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  obtain ⟨O,hO,hx,Rl,Sl,hr,hs,hRl,hSl,hx',hV,hk,N,hN,hc,o₀,hfield⟩ := hloc x₀
  let D' := fun x : O => D x.val
  let C' := fun x : O => C x.val
  let c : O := ⟨x₀,hx'⟩
  let V := StableComparisonCoordinates.domain D' C' U Rl Sl hRl hSl c
  let f : N → B := fun x => x.val.val.val
  have hf : Topology.IsOpenEmbedding f :=
    hO.isOpenEmbedding_subtypeVal.comp (hV.isOpenEmbedding_subtypeVal.comp hN.isOpenEmbedding_subtypeVal)
  let center : N := ⟨⟨c,StableComparisonCoordinates.center_mem_domain D' C' U Rl Sl hRl hSl c⟩,hc⟩
  let e₀ := (b x₀).equivFunL.symm
  let k (x : N) : (Fin m → ℝ) ≃L[ℝ] (((D (f x)).restrictScalars ℝ).coprod (C (f x))).ker :=
    e₀.trans (SplitKernelFamily.kernelEquiv _ _ (hRl c) x.val.property.1)
  have hk' : Continuous (fun x : N =>
      ((((D (f x)).restrictScalars ℝ).coprod (C (f x))).ker.subtypeL).comp
        (k x).toContinuousLinearMap) := by
    change Continuous (fun x : N => (SplitKernelFamily.frame
      (((D x₀).restrictScalars ℝ).coprod (C x₀)) (Rl c) (hRl c)
      (((D x.val.val.val).restrictScalars ℝ).coprod (C x.val.val.val))).comp e₀.toContinuousLinearMap)
    exact (hk.comp continuous_subtype_val).clm_comp continuous_const
  let om := Orientation.map (Fin m) e₀.symm.toLinearEquiv o₀
  have heq (x : N) :
      GlobalKernelOrientation.field D C U R S hR hS b u l w j oW (f x) =
        Orientation.map (Fin m) (k x).toLinearEquiv om := by
    rw [hfield x.val x.property]
    change Orientation.map (Fin m)
      (SplitKernelFamily.kernelEquiv _ _ (hRl c) x.val.property.1).toLinearEquiv o₀ =
        ((Orientation.map (Fin m) e₀.symm.toLinearEquiv).trans
          (Orientation.map (Fin m) (k x).toLinearEquiv)) o₀
    rw [StableOrientationChoice.orientation_map_trans]
    congr 2
    apply LinearEquiv.ext
    intro v
    change SplitKernelFamily.kernelEquiv _ _ (hRl c) x.val.property.1 v =
      SplitKernelFamily.kernelEquiv _ _ (hRl c) x.val.property.1 (e₀ (e₀.symm v))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hc' := KernelOrientationSection.continuousAt_of_frame
    (fun x : B => ((D x).restrictScalars ℝ).coprod (C x)) hA R hR
    (fun x => (b x).equivFunL.symm) (n := m) (by simp) f hf.continuous center k hk'
    (GlobalKernelOrientation.field D C U R S hR hS b u l w j oW) om heq
  exact hf.continuousAt_iff.mp hc'
end IndexTheory.Index.GlobalContinuousKernelOrientation
#lint- only unusedArguments simpNF synTaut
