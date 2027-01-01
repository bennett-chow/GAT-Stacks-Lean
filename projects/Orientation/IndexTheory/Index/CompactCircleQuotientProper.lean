import IndexTheory.Index.UniversalCircleQuotient4
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CompactCircleQuotientProper
open Set Topology

/-- Compact-group orbit fibers are compact actual images of the group. -/
theorem compact_fibers {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (q : Quotient (MulAction.orbitRel G X)) :
    IsCompact ((Quotient.mk (MulAction.orbitRel G X)) ⁻¹' {q}) := by
  induction q using Quotient.inductionOn with
  | h x =>
    have he : (Quotient.mk (MulAction.orbitRel G X)) ⁻¹' {Quotient.mk _ x} =
        (fun g : G => g • x) '' (Set.univ : Set G) := by
      ext y
      simp only [mem_preimage,mem_singleton_iff,Quotient.eq,mem_image,mem_univ,true_and]
      rfl
    rw [he]
    exact isCompact_univ.image (continuous_id.smul continuous_const)

/-- For the actual compact continuous Circle action the quotient map is
proper: closedness and compact orbit fibers are proved, not assumed. -/
theorem quotient_isProper {X : Type*} [TopologicalSpace X]
    (a : MulAction Circle X) (hcont : @ContinuousSMul Circle X a.toSMul inferInstance inferInstance) :
    letI := a
    IsProperMap (Quotient.mk (MulAction.orbitRel Circle X)) := by
  let := a
  let := hcont
  exact isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_quot_mk, MulAction.isClosedMap_quotient, compact_fibers⟩

/-- Transparent exact compact-preimage contract on the SAME original
subtype and quotient. Naming it avoids repeated expansion of actual geometry. -/
def OriginalPackage {X : Type*} [NormedAddCommGroup X]
    (S : Set X) (a : MulAction Circle S) : Prop :=
    letI := a
    IsProperMap (Quotient.mk (MulAction.orbitRel Circle S)) ∧
    ∀ K : Set (UniversalCircleQuotient4.orbitQuotient a), IsCompact K →
      IsCompact ((Quotient.mk (MulAction.orbitRel Circle S)) ⁻¹' K) ∧
      IsCompact (Subtype.val '' ((Quotient.mk (MulAction.orbitRel Circle S)) ⁻¹' K))

/-- The SAME actual compact quotient set has compact full preimage in the
original level subtype, hence compact image in the original ambient carrier.
This is not a chosen global section or an unproved compact-lift assertion. -/
theorem compact_original {X : Type*} [NormedAddCommGroup X]
    (S : Set X) (a : MulAction Circle S)
    (hcont : @ContinuousSMul Circle S a.toSMul inferInstance inferInstance) :
    OriginalPackage S a := by
  let := a
  have hp := quotient_isProper a hcont
  refine ⟨hp,?_⟩
  intro K hK
  have hk := hp.isCompact_preimage hK
  exact ⟨hk,hk.image continuous_subtype_val⟩
end IndexTheory.Index.CompactCircleQuotientProper
#lint- only unusedArguments simpNF synTaut
