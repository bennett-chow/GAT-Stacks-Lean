import Continuation.KirbySiebenmannRealProjectiveBundle.Chart

/-! The ordinary fiber bundle of the actual lines in each given real vector fiber. -/
noncomputable section
open Bundle Set Topology
open scoped Bundle LinearAlgebra.Projectivization
namespace Smoothability.RealProjectiveBundle
universe u v w
variable {B : Type u} [TopologicalSpace B] (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The transition on the whole projective fiber sends the line of v to the line of
the same original vector coordinate change applied to v. -/
theorem chart_change (i j b : B)
    (hb : b ∈ (trivializationAt F E i).baseSet ∩ (trivializationAt F E j).baseSet)
    (l : ℙ ℝ F) :
    chart F E j ((chart F E i).toPartialEquiv.symm (b, l)) =
      (b, Projectivization.map
        ((trivializationAt F E i).coordChangeL ℝ
          (trivializationAt F E j) b).toLinearEquiv.toLinearMap
        ((trivializationAt F E i).coordChangeL ℝ (trivializationAt F E j) b).injective l) := by
  have h : (chartLinearEquiv F E i b).symm.trans (chartLinearEquiv F E j b) =
      (trivializationAt F E i).coordChangeL ℝ (trivializationAt F E j) b := by
    rw [chartLinearEquiv_of_mem F E i b hb.1, chartLinearEquiv_of_mem F E j b hb.2]
    exact Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ hb
  induction l using Projectivization.ind with
  | h v hv =>
    apply Prod.ext
    · rfl
    · exact congrArg (Projectivization.mk' ℝ)
        (Subtype.ext (congrArg (fun A : F ≃L[ℝ] F => A v) h))

private theorem continuous_change (i j : B) :
    ContinuousOn (chart F E j ∘ (chart F E i).toPartialEquiv.symm)
      ((chart F E i).target ∩ (chart F E i).toPartialEquiv.symm ⁻¹' (chart F E j).source) := by
  let U := (trivializationAt F E i).baseSet ∩ (trivializationAt F E j).baseSet
  let D := (chart F E i).target ∩ (chart F E i).toPartialEquiv.symm ⁻¹' (chart F E j).source
  let A (p : U) := (trivializationAt F E i).coordChangeL ℝ (trivializationAt F E j) p.val
  have hA : Continuous (fun p : U => (A p).toContinuousLinearMap) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_coordChange ℝ _ _)
  have hc : Continuous (fun z : U × F => A z.1 z.2) :=
    (hA.comp continuous_fst).clm_apply continuous_snd
  have hP := Projectivization.continuous_map_real_family
    (fun p : U => (A p).toLinearEquiv.toLinearMap) (fun p => (A p).injective) hc
  have hm (z : D) : z.val.1 ∈ U := ⟨z.property.1.1, z.property.2⟩
  let q (z : D) : U × ℙ ℝ F := (⟨z.val.1, hm z⟩, z.val.2)
  have hq : Continuous q :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk hm).prodMk
      (continuous_snd.comp continuous_subtype_val)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact ((continuous_fst.comp continuous_subtype_val).prodMk (hP.comp hq)).congr
    (fun z => (chart_change F E i j z.val.1 (hm z) z.val.2).symm)

variable [∀ b, ContinuousConstSMul ℝ (E b)]

def prebundle : FiberPrebundle (ℙ ℝ F) (fun b => ℙ ℝ (E b)) where
  pretrivializationAtlas := range (chart F E)
  pretrivializationAt := chart F E
  mem_base_pretrivializationAt := mem_baseSet_trivializationAt F E
  pretrivialization_mem_atlas b := ⟨b, rfl⟩
  continuous_trivChange := by
    rintro _ ⟨j, rfl⟩ _ ⟨i, rfl⟩
    exact continuous_change F E i j
  totalSpaceMk_isInducing b :=
    (isInducing_prodMkRight b).comp
      (Projectivization.realHomeomorph (chartLinearEquiv F E b b)).isInducing

instance instTotalSpaceTopology : TopologicalSpace (TotalSpace (ℙ ℝ F) (fun b => ℙ ℝ (E b))) :=
  (prebundle F E).totalSpaceTopology

instance instFiberBundle : FiberBundle (ℙ ℝ F) (fun b => ℙ ℝ (E b)) :=
  (prebundle F E).toFiberBundle

end Smoothability.RealProjectiveBundle
