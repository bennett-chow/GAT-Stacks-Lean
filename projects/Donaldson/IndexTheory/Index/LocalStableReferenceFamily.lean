import IndexTheory.Index.StableKernelFamilyComparison
import IndexTheory.Index.ComplexKernelFrames
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.LocalStableReferenceFamily
open Set Topology
variable {B E F W : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Exact local continuous stable-comparison data on the original kernel
families. All right inverses and their continuity are conclusions. The
whole-total-space comparison has the previously fixed actual fiber CLE. -/
def Package (D : B → E →L[ℂ] F) (C : B → W →L[ℝ] F)
    (U : Submodule ℂ F) (b₀ : B) : Prop :=
  ∃ O : Set B, IsOpen O ∧ b₀ ∈ O ∧
  ∃ R : O → F →L[ℝ] E × W,
  ∃ S : O → F →L[ℂ] E × U,
    Continuous R ∧ Continuous S ∧
  ∃ hR : ∀ b : O, (((D b.val).restrictScalars ℝ).coprod (C b.val)).comp (R b) =
    ContinuousLinearMap.id ℝ F,
  ∃ hS : ∀ b : O, (FiniteComplexStabilizer.complexAugmented U (D b.val)).comp (S b) =
    ContinuousLinearMap.id ℂ F,
  ∃ H : StabilizationTransition.SplitTotal (V := U)
      (fun b : O => ((D b.val).restrictScalars ℝ).coprod (C b.val)) ≃ₜ
    StabilizationTransition.SplitTotal (V := W)
      (fun b : O => FiniteComplexStabilizer.complexAugmented U (D b.val)),
    (∀ z, (H z).val.1 = z.val.1) ∧
    (∀ (b : O) (x : (((D b.val).restrictScalars ℝ).coprod (C b.val)).ker × U),
      (H ⟨(b,(x.1.val,x.2)),x.1.property⟩).val.2 =
        (((StableKernelComparison.realComplexEquivalence (D b.val) (C b.val) U (R b) (S b)
          (hR b) (hS b) x).1 : E × U),
          (StableKernelComparison.realComplexEquivalence (D b.val) (C b.val) U (R b) (S b)
            (hR b) (hS b) x).2))

/-- Produce actual continuous inverse families by inverting the existing
fixed-projection coordinates on an open neighborhood. The complex inverse
remains genuinely complex; the real W is never assigned a complex structure. -/
theorem exists_package [CompleteSpace E] [CompleteSpace W]
    (D : B → E →L[ℂ] F) (C : B → W →L[ℝ] F)
    (hD : Continuous D) (hC : Continuous C)
    (U : Submodule ℂ F) [CompleteSpace U] (b₀ : B)
    (R₀ : F →L[ℝ] E × W) (S₀ : F →L[ℂ] E × U)
    (hR₀ : (((D b₀).restrictScalars ℝ).coprod (C b₀)).comp R₀ =
      ContinuousLinearMap.id ℝ F)
    (hS₀ : (FiniteComplexStabilizer.complexAugmented U (D b₀)).comp S₀ =
      ContinuousLinearMap.id ℂ F) : Package D C U b₀ := by
  let A := fun b => ((D b).restrictScalars ℝ).coprod (C b)
  let T := fun b => FiniteComplexStabilizer.complexAugmented U (D b)
  have ha : Continuous A := by
    change Continuous (fun b => ((D b).restrictScalars ℝ).coprod (C b))
    have hd : Continuous (fun b => (D b).restrictScalars ℝ) :=
      (ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ ℝ).continuous.comp hD
    have he : (fun b => ((D b).restrictScalars ℝ).coprod (C b)) =
        fun b => ((D b).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ E W) +
          (C b).comp (ContinuousLinearMap.snd ℝ E W) := by
      funext b
      apply ContinuousLinearMap.ext
      intro x
      rfl
    rw [he]
    exact (hd.clm_comp continuous_const).add (hC.clm_comp continuous_const)
  have ht : Continuous T := by
    change Continuous (fun b => (D b).coprod U.subtypeL)
    have he : (fun b => (D b).coprod U.subtypeL) =
        fun b => (D b).comp (ContinuousLinearMap.fst ℂ E U) +
          U.subtypeL.comp (ContinuousLinearMap.snd ℂ E U) := by
      funext b
      apply ContinuousLinearMap.ext
      intro x
      rfl
    rw [he]
    exact (hD.clm_comp continuous_const).add continuous_const
  let O := A ⁻¹' SplitKernelFamily.domain (A b₀) R₀ hR₀ ∩
    T ⁻¹' ComplexKernelFrames.domain (T b₀) S₀ hS₀
  have ho : IsOpen O := ((SplitKernelFamily.isOpen_domain _ _ _).preimage ha).inter
    ((ComplexKernelFrames.isOpen_domain _ _ _).preimage ht)
  have hb : b₀ ∈ O := ⟨SplitKernelFamily.center_mem_domain _ _ _,
    ComplexKernelFrames.center_mem_domain _ _ _⟩
  let R := fun b : O => SplitKernelFamily.rightInverse (A b₀) R₀ hR₀ (A b.val)
  let S := fun b : O => ComplexKernelFrames.rightInverse (T b₀) S₀ hS₀ (T b.val)
  have hr : Continuous R := (SplitKernelFamily.continuousOn_rightInverse _ _ _).comp_continuous
    (ha.comp continuous_subtype_val) (fun b => b.property.1)
  have hs : Continuous S := (ComplexKernelFrames.continuousOn_rightInverse _ _ _).comp_continuous
    (ht.comp continuous_subtype_val) (fun b => b.property.2)
  have hrid (b : O) : (A b.val).comp (R b) = ContinuousLinearMap.id ℝ F :=
    SplitKernelFamily.comp_rightInverse _ _ _ b.property.1
  have hsid (b : O) : (T b.val).comp (S b) = ContinuousLinearMap.id ℂ F :=
    ComplexKernelFrames.comp_rightInverse _ _ _ b.property.2
  let H := ComplexStableKernelFamilyComparison.totalHomeomorph
    (fun b : O => D b.val) (fun b : O => C b.val) U R S hrid hsid
    (hC.comp continuous_subtype_val) hr hs
  exact ⟨O,ho,hb,R,S,hr,hs,hrid,hsid,H,
    ComplexStableKernelFamilyComparison.totalHomeomorph_base _ _ _ _ _ _ _ _ _ _,
    ComplexStableKernelFamilyComparison.totalHomeomorph_fiber _ _ _ _ _ _ _ _ _ _⟩
end IndexTheory.Index.LocalStableReferenceFamily
#lint- only unusedArguments simpNF synTaut
