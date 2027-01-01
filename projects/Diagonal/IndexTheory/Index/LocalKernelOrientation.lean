import IndexTheory.Index.CalibratedKernelOrientation
import IndexTheory.Index.RealComplexStableOrientation
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.LocalKernelOrientation
open Set Topology Module
variable {B E F W : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Constructed actual local kernel orientation section, retaining the produced
inverse families, original kernel frames, original stabilizers and actual
finite-model comparison maps. The orientation section is represented by a constant genuine kernel-model orientation. No oriented-family premise is included. -/
def Package (D : B → E →L[ℂ] F) (C : B → W →L[ℝ] F) (U : Submodule ℂ F) (b₀ : B) : Prop :=
  ∃ O : Set B, IsOpen O ∧ b₀ ∈ O ∧
  ∃ R : O → F →L[ℝ] E × W,
  ∃ S : O → F →L[ℂ] E × U,
    Continuous R ∧ Continuous S ∧
  ∃ hR : ∀ b : O, (((D b.val).restrictScalars ℝ).coprod (C b.val)).comp (R b) = ContinuousLinearMap.id ℝ F,
  ∃ hS : ∀ b : O, (FiniteComplexStabilizer.complexAugmented U (D b.val)).comp (S b) = ContinuousLinearMap.id ℂ F,
  ∃ hb : b₀ ∈ O,
    let D' := fun b : O => D b.val
    let C' := fun b : O => C b.val
    let x₀ : O := ⟨b₀,hb⟩
    let V := StableComparisonCoordinates.domain D' C' U R S hR hS x₀
    IsOpen V ∧
    Continuous (fun x : V => (StableComparisonCoordinates.equivalence D' C' U R S hR hS x₀ x).toContinuousLinearMap) ∧
    ∀ (m n r s : ℕ)
      (b : Basis (Fin m) ℝ (((D b₀).restrictScalars ℝ).coprod (C b₀)).ker)
      (u : Basis (Fin n) ℂ U)
      (l : Basis (Fin r) ℂ (FiniteComplexStabilizer.complexAugmented U (D b₀)).ker)
      (w : Basis (Fin s) ℝ W)
      (j : (Fin m ⊕ (Fin n × Fin 2)) ≃ ((Fin r × Fin 2) ⊕ Fin s)),
      ∀ oW : Orientation ℝ W (Fin s),
      let c : V := ⟨x₀,StableComparisonCoordinates.center_mem_domain D' C' U R S hR hS x₀⟩
      let o₀ := (OrientationFactorCancellation.stableOrientationTransfer b
        (ComplexReferenceOrientation.realBasis u) (ComplexReferenceOrientation.realBasis l) w
        (StableComparisonCoordinates.equivalence D' C' U R S hR hS x₀ c).toLinearEquiv j).symm oW
      ∃ N : Set V, IsOpen N ∧ c ∈ N ∧ ∀ x ∈ N,
        let k := SplitKernelFamily.kernelEquiv _ _ (hR x₀) x.property.1
        let f := ComplexKernelFrames.kernelEquiv _ _ (hS x₀) x.property.2
        RealComplexStableOrientation.kernelOrientation (D x.val.val) (C x.val.val) U
          (R x.val) (S x.val) (hR x.val) (hS x.val)
          (b.map k.toLinearEquiv) u (l.map f.toLinearEquiv) w j oW =
        Orientation.map (Fin m) k.toLinearEquiv o₀

/-- Produce actual local norm continuity and orientation coherence from
the already constructed inverse families. Kernel finite dimensionality is
proved from the actual Fredholm complex reference and the stable comparison. -/
theorem of_package [CompleteSpace E] [FiniteDimensional ℝ W]
    (D : B → E →L[ℂ] F) (C : B → W →L[ℝ] F) (U : Submodule ℂ F)
    [FiniteDimensional ℂ U] (b₀ : B) (hD : Continuous D) (hC : Continuous C)
    (hf : (D b₀).IsFredholm) (hp : LocalStableReferenceFamily.Package D C U b₀) :
    Package D C U b₀ := by
  obtain ⟨O,ho,hb,R,S,hr,hs,hR,hS,_,_,_⟩ := hp
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  let x₀ : O := ⟨b₀,hb⟩
  let : FiniteDimensional ℂ (FiniteComplexStabilizer.complexAugmented U (D b₀)).ker :=
    FiniteComplexStabilizer.finiteDimensional_referenceKernel U (D b₀) hf
  let : FiniteDimensional ℝ (((D b₀).restrictScalars ℝ).coprod (C b₀)).ker :=
    RealComplexStableOrientation.finiteDimensional_kernel (D b₀) (C b₀) U (R x₀) (S x₀)
      (hR x₀) (hS x₀)
  let : FiniteDimensional ℝ ((((D ∘ (Subtype.val : O → B)) x₀).restrictScalars ℝ).coprod
      ((C ∘ (Subtype.val : O → B)) x₀)).ker := by
    change FiniteDimensional ℝ (((D b₀).restrictScalars ℝ).coprod (C b₀)).ker
    infer_instance
  refine ⟨O,ho,hb,R,S,hr,hs,hR,hS,hb,?_,?_,?_⟩
  · exact StableComparisonCoordinates.isOpen_domain _ _ _ _ _ _ _ x₀
      (hD.comp continuous_subtype_val) (hC.comp continuous_subtype_val)
  · exact StableComparisonCoordinates.continuous_equivalence _ _ _ _ _ _ _ x₀
      (hD.comp continuous_subtype_val) (hC.comp continuous_subtype_val) hr hs
  intro m n r s b u l w j oW
  exact CalibratedKernelOrientation.local_section U _ _ _ _ _ _ x₀
    (hD.comp continuous_subtype_val) (hC.comp continuous_subtype_val) hr hs b u l w j oW
end IndexTheory.Index.LocalKernelOrientation
#lint- only unusedArguments simpNF synTaut
