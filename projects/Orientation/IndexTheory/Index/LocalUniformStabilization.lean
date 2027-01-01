import IndexTheory.Index.CompactFredholmStabilization
import IndexTheory.Index.MovingCurvatureHomotopy
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.LocalUniformStabilization
open Set Topology
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual operators admitting an actual bounded right inverse. -/
def splitDomain : Set (E →L[ℝ] F) :=
  {T | ∃ R : F →L[ℝ] E, T.comp R = ContinuousLinearMap.id ℝ F}

/-- Openness follows from the existing explicit inverse of the fixed-kernel
projection paired with the varying actual operator. -/
theorem isOpen_splitDomain [CompleteSpace E] : IsOpen (splitDomain (E := E) (F := F)) := by
  apply isOpen_iff_mem_nhds.mpr
  intro T hT
  obtain ⟨R,hR⟩ := hT
  exact Filter.mem_of_superset
    ((SplitKernelFamily.isOpen_domain T R hR).mem_nhds
      (SplitKernelFamily.center_mem_domain T R hR))
    (fun S hS => ⟨SplitKernelFamily.rightInverse T R hR S,
      SplitKernelFamily.comp_rightInverse T R hR hS⟩)

/-- A common finite stabilizer for the compact center family remains valid
on an open neighborhood of the original point, simultaneously for every
parameter in the compact set. No compactness of the point neighborhood is
assumed. -/
theorem exists_local_uniform_stabilizer [CompleteSpace E]
    {P T : Type*} [TopologicalSpace P] [TopologicalSpace T]
    (D : P × T → E →L[ℝ] F) (hD : Continuous D)
    (p₀ : P) (K : Set T) (hK : IsCompact K)
    (hf : ∀ t ∈ K, (D (p₀,t)).IsFredholm) :
    ∃ W : Submodule ℝ F, FiniteDimensional ℝ W ∧
      ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧
        ∀ p ∈ U, ∀ t ∈ K, ∃ R : F →L[ℝ] E × W,
          (CompactFredholmStabilization.augmented W (D (p,t))).comp R =
            ContinuousLinearMap.id ℝ F := by
  have hc : Continuous (fun t : T => D (p₀,t)) :=
    hD.comp (continuous_const.prodMk continuous_id)
  obtain ⟨W,hW,hR⟩ := CompactFredholmStabilization.exists_common_stabilizer
    ((fun t => D (p₀,t)) '' K) (hK.image hc)
    (by rintro A ⟨t,ht,rfl⟩; exact hf t ht)
  let : FiniteDimensional ℝ W := hW
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  let A : P × T → E × W →L[ℝ] F := fun pt =>
    CompactFredholmStabilization.augmented W (D pt)
  have hA : Continuous A := by
    change Continuous (fun pt => (D pt).comp (ContinuousLinearMap.fst ℝ E W) +
      W.subtypeL.comp (ContinuousLinearMap.snd ℝ E W))
    fun_prop
  have ho : IsOpen (A ⁻¹' splitDomain) := isOpen_splitDomain.preimage hA
  have hp : ({p₀} : Set P) ×ˢ K ⊆ A ⁻¹' splitDomain := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    have hpeq : p = p₀ := Set.mem_singleton_iff.mp hp
    subst p
    exact hR (D (p₀,t)) ⟨t,ht,rfl⟩
  obtain ⟨U,V,hU,_hV,hpU,hKV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK ho hp
  refine ⟨W,hW,U,hU,hpU (Set.mem_singleton p₀),?_⟩
  intro p hp t ht
  exact hUV ⟨hp,hKV ht⟩

/-- Apply uniform stabilization to the genuine moving curvature homotopy.
The neighborhood lies in the actual split-kernel point domain, and the
single W stays a literal subspace of the original curvature target. -/
theorem curvature_neighborhood
    {P V Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace (P × V)] [CompleteSpace Z]
    (G : P × V → F) (x₀ : P × V) (R₀ : F →L[ℝ] P × V)
    (hR₀ : (fderiv ℝ G x₀).comp R₀ = ContinuousLinearMap.id ℝ F)
    (hG : ContDiff ℝ ∞ G) (f1 f2 : P × V → Z)
    (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2)
    (hb : (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x₀).IsFredholm)
    (hc : IsCompactOperator (fderiv ℝ f1 x₀ - fderiv ℝ f2 x₀)) :
    ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧
      ∃ U : Set (MovingCurvatureHomotopy.domain G x₀ R₀ hR₀),
        IsOpen U ∧ ⟨x₀,MovingCurvatureHomotopy.center_mem_domain G x₀ R₀ hR₀⟩ ∈ U ∧
        ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∃ R : Z →L[ℝ] (fderiv ℝ G x₀).ker × W,
            (CompactFredholmStabilization.augmented W
              (MovingCurvatureHomotopy.family G x₀ R₀ hR₀ f1 f2 (x,t))).comp R =
                ContinuousLinearMap.id ℝ Z := by
  let : CompleteSpace (fderiv ℝ G x₀).ker :=
    (fderiv ℝ G x₀).isClosed_ker.completeSpace_coe
  apply exists_local_uniform_stabilizer
    (MovingCurvatureHomotopy.family G x₀ R₀ hR₀ f1 f2)
    (MovingCurvatureHomotopy.continuous_family G x₀ R₀ hR₀ hG f1 f2 h1 h2)
    ⟨x₀,MovingCurvatureHomotopy.center_mem_domain G x₀ R₀ hR₀⟩
    (Set.Icc (0 : ℝ) 1) isCompact_Icc
  intro t _ht
  exact (MovingCurvatureHomotopy.fredholm_index G x₀ R₀ hR₀ f1 f2
    (⟨x₀,MovingCurvatureHomotopy.center_mem_domain G x₀ R₀ hR₀⟩,t) hb hc).1

end IndexTheory.Index.LocalUniformStabilization
#lint- only unusedArguments simpNF synTaut
