import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ParameterQuotientChart
open Set Topology
variable {K Q : Type*} [TopologicalSpace K] [TopologicalSpace Q]
  {U : Set K} [Nonempty U]

/-- A proved open parametrization by an actual open kernel domain gives an
ordinary chart on its literal quotient image. -/
def chart (hU : IsOpen U) (j : U → Q) (hj : IsOpenEmbedding j) :
    OpenPartialHomeomorph Q K :=
  (hj.toOpenPartialHomeomorph j).symm.trans
    (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → K))

theorem chart_source (hU : IsOpen U) (j : U → Q) (hj : IsOpenEmbedding j) :
    (chart hU j hj).source=range j := by
  simp [chart]

theorem chart_target (hU : IsOpen U) (j : U → Q) (hj : IsOpenEmbedding j) :
    (chart hU j hj).target=U := by
  simp [chart]

theorem chart_apply (hU : IsOpen U) (j : U → Q) (hj : IsOpenEmbedding j) (v : U) :
    chart hU j hj (j v)=v.val := by
  change ((hj.toOpenPartialHomeomorph j).symm (j v)).val=v.val
  rw [hj.toOpenPartialHomeomorph_left_inv]

theorem chart_symm_apply (hU : IsOpen U) (j : U → Q) (hj : IsOpenEmbedding j)
    (v : K) (hv : v ∈ U) :
    (chart hU j hj).symm v=j ⟨v,hv⟩ := by
  change j ((hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : U → K)).symm v)=j ⟨v,hv⟩
  congr 1
  exact hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv (Subtype.val : U → K) (x := ⟨v,hv⟩)

end IndexTheory.Index.ParameterQuotientChart
#lint- only unusedArguments simpNF synTaut
