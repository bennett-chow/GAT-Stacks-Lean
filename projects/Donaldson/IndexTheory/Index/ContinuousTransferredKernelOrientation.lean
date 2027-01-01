import IndexTheory.Index.GivenKernelOrientationSection
import IndexTheory.Index.GlobalKernelOrientation
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ContinuousTransferredKernelOrientation
open Module Set Topology Bundle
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
  (w : Basis (Fin s) ℝ W)
  (j : (Fin m ⊕ (Fin n × Fin 2)) ≃ ((Fin r × Fin 2) ⊕ Fin s))
  (oW : Orientation ℝ W (Fin s))

/-- Transfer the actual stable orientation along a given base map into a
given whole-kernel bundle. The exact constant ambient reconstruction proves
continuity; neither pointwise fiber identifications nor inverse choices are
assumed continuous. -/
theorem continuous_section
    (hloc : GlobalKernelOrientation.LocallyFramed D C U R S hR hS b u l w j oW)
    {B' E' F' ι : Type*} [TopologicalSpace B']
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (A : B' → E' →L[ℝ] F') (Z : VectorBundleCore ℝ B' (Fin m → ℝ) ι)
    (e : ∀ y, (Fin m → ℝ) ≃L[ℝ] (A y).ker)
    (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (hbase : ∀ z, (H z).val.1 = z.1)
    (he : ∀ y v, (H ⟨y,v⟩).val.2 = (e y v : E'))
    (f : B → B') (hf : Continuous f)
    (q : ∀ x, (((D x).restrictScalars ℝ).coprod (C x)).ker ≃L[ℝ] (A (f x)).ker)
    (J : E × W →L[ℝ] E') (hq : ∀ x v, (q x v : E') = J v.val) :
    Continuous (GivenKernelOrientationSection.alongSection A Z e (n := m) (by simp) f
      (fun x => Orientation.map (Fin m) (q x).toLinearEquiv
        (GlobalKernelOrientation.field D C U R S hR hS b u l w j oW x))) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  obtain ⟨O,hO,hx,Rl,Sl,hr,hs,hRl,hSl,hx',hV,hk,N,hN,hc,o₀,hfield⟩ := hloc x₀
  let D' := fun x : O => D x.val
  let C' := fun x : O => C x.val
  let c : O := ⟨x₀,hx'⟩
  let ψ : N → B := fun x => x.val.val.val
  have hψ : Topology.IsOpenEmbedding ψ :=
    hO.isOpenEmbedding_subtypeVal.comp (hV.isOpenEmbedding_subtypeVal.comp hN.isOpenEmbedding_subtypeVal)
  let center : N := ⟨⟨c,StableComparisonCoordinates.center_mem_domain D' C' U Rl Sl hRl hSl c⟩,hc⟩
  let e₀ := (b x₀).equivFunL.symm
  let k₀ (x : N) : (Fin m → ℝ) ≃L[ℝ] (((D (ψ x)).restrictScalars ℝ).coprod (C (ψ x))).ker :=
    e₀.trans (SplitKernelFamily.kernelEquiv _ _ (hRl c) x.val.property.1)
  let k (x : N) := (k₀ x).trans (q (ψ x))
  have hk₀ : Continuous (fun x : N =>
      (((D (ψ x)).restrictScalars ℝ).coprod (C (ψ x))).ker.subtypeL.comp
        (k₀ x).toContinuousLinearMap) := by
    change Continuous (fun x : N => (SplitKernelFamily.frame
      (((D x₀).restrictScalars ℝ).coprod (C x₀)) (Rl c) (hRl c)
      (((D x.val.val.val).restrictScalars ℝ).coprod (C x.val.val.val))).comp e₀.toContinuousLinearMap)
    exact (hk.comp continuous_subtype_val).clm_comp continuous_const
  have hk' : Continuous (fun x : N => (A (f (ψ x))).ker.subtypeL.comp (k x).toContinuousLinearMap) := by
    have heq : (fun x : N => (A (f (ψ x))).ker.subtypeL.comp (k x).toContinuousLinearMap) =
        fun x : N => J.comp
          ((((D (ψ x)).restrictScalars ℝ).coprod (C (ψ x))).ker.subtypeL.comp (k₀ x).toContinuousLinearMap) := by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      exact hq (ψ x) (k₀ x v)
    rw [heq]
    exact continuous_const.clm_comp hk₀
  let om := Orientation.map (Fin m) e₀.symm.toLinearEquiv o₀
  have heq (x : N) :
      Orientation.map (Fin m) (q (ψ x)).toLinearEquiv
        (GlobalKernelOrientation.field D C U R S hR hS b u l w j oW (ψ x)) =
        Orientation.map (Fin m) (k x).toLinearEquiv om := by
    rw [hfield x.val x.property]
    change ((Orientation.map (Fin m)
      (SplitKernelFamily.kernelEquiv _ _ (hRl c) x.val.property.1).toLinearEquiv).trans
      (Orientation.map (Fin m) (q (ψ x)).toLinearEquiv)) o₀ =
      ((Orientation.map (Fin m) e₀.symm.toLinearEquiv).trans
        (Orientation.map (Fin m) (k x).toLinearEquiv)) o₀
    rw [StableOrientationChoice.orientation_map_trans, StableOrientationChoice.orientation_map_trans]
    congr 2
    apply LinearEquiv.ext
    intro v
    change q (ψ x) (SplitKernelFamily.kernelEquiv _ _ (hRl c) x.val.property.1 v) =
      q (ψ x) (SplitKernelFamily.kernelEquiv _ _ (hRl c) x.val.property.1 (e₀ (e₀.symm v)))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hlocal := GivenKernelOrientationSection.continuousAt_along_of_frame
    A Z e (n := m) (by simp) H hbase he (f ∘ ψ) (hf.comp hψ.continuous) center k hk'
    (fun x : N => Orientation.map (Fin m) (q (ψ x)).toLinearEquiv
      (GlobalKernelOrientation.field D C U R S hR hS b u l w j oW (ψ x))) om heq
  change ContinuousAt ((GivenKernelOrientationSection.alongSection A Z e (n := m) (by simp) f
    (fun x => Orientation.map (Fin m) (q x).toLinearEquiv
      (GlobalKernelOrientation.field D C U R S hR hS b u l w j oW x))) ∘ ψ) center at hlocal
  exact hψ.continuousAt_iff.mp hlocal

end IndexTheory.Index.ContinuousTransferredKernelOrientation
#lint- only unusedArguments simpNF checkType synTaut
