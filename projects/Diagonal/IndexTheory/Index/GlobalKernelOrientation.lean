import IndexTheory.Index.LocalKernelOrientation
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.GlobalKernelOrientation
open Module Set Topology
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

/-- A selected orientation of every original real augmented kernel. No
continuity of the arbitrary pointwise inverse or basis choices is assumed. -/
def field (x : B) : Orientation ℝ (((D x).restrictScalars ℝ).coprod (C x)).ker (Fin m) :=
  RealComplexStableOrientation.kernelOrientation (D x) (C x) U (R x) (S x)
    (hR x) (hS x) (b x) u (l x) w j oW

/-- Exact local representation of the actual selected orientation field in
original split-kernel frames, retaining the actual local inverse witnesses. -/
def LocallyFramed : Prop :=
  ∀ x₀ : B,
    ∃ O : Set B, IsOpen O ∧ x₀ ∈ O ∧
    ∃ Rl : O → F →L[ℝ] E × W,
    ∃ Sl : O → F →L[ℂ] E × U,
      Continuous Rl ∧ Continuous Sl ∧
    ∃ hRl : ∀ x : O, (((D x.val).restrictScalars ℝ).coprod (C x.val)).comp (Rl x) = ContinuousLinearMap.id ℝ F,
    ∃ hSl : ∀ x : O, (FiniteComplexStabilizer.complexAugmented U (D x.val)).comp (Sl x) = ContinuousLinearMap.id ℂ F,
    ∃ hx : x₀ ∈ O,
      let D' := fun x : O => D x.val
      let C' := fun x : O => C x.val
      let c : O := ⟨x₀,hx⟩
      let V := StableComparisonCoordinates.domain D' C' U Rl Sl hRl hSl c
      IsOpen V ∧
      Continuous (fun x : V => SplitKernelFamily.frame
        (((D x₀).restrictScalars ℝ).coprod (C x₀)) (Rl c) (hRl c)
        (((D x.val.val).restrictScalars ℝ).coprod (C x.val.val))) ∧
      ∃ N : Set V, IsOpen N ∧
        (⟨c,StableComparisonCoordinates.center_mem_domain D' C' U Rl Sl hRl hSl c⟩ : V) ∈ N ∧
        ∃ o₀ : Orientation ℝ (((D x₀).restrictScalars ℝ).coprod (C x₀)).ker (Fin m),
          ∀ x ∈ N,
            field D C U R S hR hS b u l w j oW x.val.val =
              Orientation.map (Fin m)
                (SplitKernelFamily.kernelEquiv _ _ (hRl c) x.property.1).toLinearEquiv o₀

/-- Construct the local orientation representations of the selected field.
No continuity of arbitrary global inverse or basis choices is assumed. -/
theorem locally_framed [CompleteSpace E]
    (hD : Continuous D) (hC : Continuous C) (hFred : ∀ x, (D x).IsFredholm) :
    LocallyFramed D C U R S hR hS b u l w j oW := by
  intro x₀
  let : FiniteDimensional ℝ W := w.finiteDimensional_of_finite
  let : FiniteDimensional ℂ U := u.finiteDimensional_of_finite
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  have hp := LocalKernelOrientation.of_package D C U x₀ hD hC (hFred x₀)
    (LocalStableReferenceFamily.exists_package D C hD hC U x₀ (R x₀) (S x₀) (hR x₀) (hS x₀))
  obtain ⟨O,ho,hx,Rl,Sl,hr,hs,hRl,hSl,hx',hV,_,hloc⟩ := hp
  let c : O := ⟨x₀,hx'⟩
  let V := StableComparisonCoordinates.domain
    (fun x : O => D x.val) (fun x : O => C x.val) U Rl Sl hRl hSl c
  have ha : Continuous (fun x : B => ((D x).restrictScalars ℝ).coprod (C x)) := by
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
  have hk : Continuous (fun x : V => SplitKernelFamily.frame
      (((D x₀).restrictScalars ℝ).coprod (C x₀)) (Rl c) (hRl c)
      (((D x.val.val).restrictScalars ℝ).coprod (C x.val.val))) :=
    (SplitKernelFamily.continuousOn_frame _ _ _).comp_continuous
      ((ha.comp continuous_subtype_val).comp continuous_subtype_val) (fun x => x.property.1)
  obtain ⟨N,hn,hc,hN⟩ := hloc _ _ _ _ (b x₀) u (l x₀) w j oW
  let cV : V := ⟨c,StableComparisonCoordinates.center_mem_domain _ _ _ _ _ _ _ c⟩
  let o₀ := (OrientationFactorCancellation.stableOrientationTransfer (b x₀)
    (ComplexReferenceOrientation.realBasis u) (ComplexReferenceOrientation.realBasis (l x₀)) w
    (StableComparisonCoordinates.equivalence _ _ _ _ _ _ _ c cV).toLinearEquiv j).symm oW
  refine ⟨O,ho,hx,Rl,Sl,hr,hs,hRl,hSl,hx',hV,hk,N,hn,hc,o₀,?_⟩
  intro x hxN
  let k := SplitKernelFamily.kernelEquiv _ _ (hRl c) x.property.1
  let f := ComplexKernelFrames.kernelEquiv _ _ (hSl c) x.property.2
  change RealComplexStableOrientation.kernelOrientation (D x.val.val) (C x.val.val) U
    (R x.val.val) (S x.val.val) (hR x.val.val) (hS x.val.val)
    (b x.val.val) u (l x.val.val) w j oW = _
  rw [CalibratedKernelOrientation.independent_choices (D x.val.val) (C x.val.val) U
    (R x.val.val) (Rl x.val) (S x.val.val) (Sl x.val)
    (hR x.val.val) (hRl x.val) (hS x.val.val) (hSl x.val)
    (b x.val.val) ((b x₀).map k.toLinearEquiv) u u
    (l x.val.val) ((l x₀).map f.toLinearEquiv) w w j oW]
  exact hN x hxN
end IndexTheory.Index.GlobalKernelOrientation
#lint- only unusedArguments simpNF synTaut
