import IndexTheory.Index.CompactCircleSolutionQuotient
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.InvariantQuotientEmbedding
open Set Topology

/-- A continuous equivariant injection from a compact action space induces
an actual closed embedding of orbit quotients into a Hausdorff orbit quotient.
The comparison commutes with the original orbit projections. -/
theorem exists_closed_quotient_embedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction Circle X] [MulAction Circle Y] [CompactSpace X]
    [T2Space (Quotient (MulAction.orbitRel Circle Y))]
    (i : X → Y) (hi : Continuous i) (hinj : Function.Injective i)
    (heq : ∀ (z : Circle) x, i (z • x)=z • i x) :
    ∃ j : Quotient (MulAction.orbitRel Circle X) →
      Quotient (MulAction.orbitRel Circle Y),
      IsClosedEmbedding j ∧
      (∀ x, j (Quotient.mk (MulAction.orbitRel Circle X) x)=
        Quotient.mk (MulAction.orbitRel Circle Y) (i x)) ∧
      Set.range j=Quotient.mk (MulAction.orbitRel Circle Y) '' Set.range i := by
  have hrel : ∀ x y, MulAction.orbitRel Circle X x y →
      MulAction.orbitRel Circle Y (i x) (i y) := by
    rintro x y ⟨z,hz⟩
    exact ⟨z,(heq z y).symm.trans (congrArg i hz)⟩
  let j := Quotient.map i hrel
  have hj (x : X) : j (Quotient.mk (MulAction.orbitRel Circle X) x)=
      Quotient.mk (MulAction.orbitRel Circle Y) (i x) := rfl
  have hcont : Continuous j := by
    exact continuous_quot_lift _ (continuous_quot_mk.comp hi)
  have hinjQ : Function.Injective j := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro x y h
    change Quotient.mk _ (i x)=Quotient.mk _ (i y) at h
    obtain ⟨z,hz⟩ := Quotient.exact h
    apply Quotient.sound
    exact ⟨z,hinj ((heq z y).trans hz)⟩
  refine ⟨j,hcont.isClosedEmbedding hinjQ,hj,?_⟩
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    induction x using Quotient.inductionOn with
    | h x => exact ⟨i x,⟨x,rfl⟩,rfl⟩
  · rintro ⟨y,⟨x,rfl⟩,rfl⟩
    exact ⟨Quotient.mk _ x,rfl⟩

/-- Inclusion of a genuine compact invariant subset gives a closed embedding
into the full compact invariant-set orbit quotient. Both actions are literal
restrictions of the SAME ambient action. -/
theorem compact_subset_quotient_embedding {X : Type*}
    [TopologicalSpace X] [T2Space X]
    (S T : Set X) (hTS : T ⊆ S) (A : Circle → X → X)
    (h1 : ∀ x, A 1 x=x) (hm : ∀ z t x, A (z*t) x=A z (A t x))
    (hS : ∀ z x, A z x ∈ S ↔ x ∈ S)
    (hT : ∀ z x, A z x ∈ T ↔ x ∈ T)
    (hc : Continuous (fun p : Circle × X => A p.1 p.2))
    (hcS : IsCompact S) (hcT : IsCompact T) :
    letI aS := CompactCircleSolutionQuotient.invariantSetAction S A h1 hm hS
    letI aT := CompactCircleSolutionQuotient.invariantSetAction T A h1 hm hT
    ∃ j : UniversalCircleQuotient4.orbitQuotient aT →
      UniversalCircleQuotient4.orbitQuotient aS,
      IsClosedEmbedding j ∧
      (∀ x : T, j (Quotient.mk (MulAction.orbitRel Circle T) x)=
        Quotient.mk (MulAction.orbitRel Circle S) ⟨x.val,hTS x.property⟩) ∧
      Set.range j=Quotient.mk (MulAction.orbitRel Circle S) ''
        Set.range (fun x : T => (⟨x.val,hTS x.property⟩ : S)) := by
  let aS := CompactCircleSolutionQuotient.invariantSetAction S A h1 hm hS
  let aT := CompactCircleSolutionQuotient.invariantSetAction T A h1 hm hT
  let := isCompact_iff_compactSpace.mp hcT
  have hs := CompactCircleSolutionQuotient.compact_invariant_quotient S A h1 hm hS hc hcS
  let := hs.2.2.2.2.1
  apply exists_closed_quotient_embedding (fun x : T => (⟨x.val,hTS x.property⟩ : S))
  · exact continuous_subtype_val.subtype_mk _
  · intro x y h
    exact Subtype.ext (congrArg (fun x : S => x.val) h)
  · intro z x
    rfl

/-- Every literal physical-radius truncation has a closed quotient embedding
into the full fixed-parameter solution quotient, commuting with original
representatives and identifying its entire image. -/
abbrev solution_quotient_embeddings {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (G : P × E → F) (f1 : P × E → Z) (u : E)
    (A : Circle → P × E → P × E)
    (h1 : ∀ x, A 1 x=x) (hm : ∀ z t x, A (z*t) x=A z (A t x))
    (hc : Continuous (fun p : Circle × (P × E) => A p.1 p.2))
    (hG : ∀ z x, G (A z x)=(z : ℂ) • G x)
    (hf1 : ∀ z x, f1 (A z x)=f1 x)
    (hr : ∀ z x, ‖u+(A z x).2‖=‖u+x.2‖)
    (η : Z) (hcompact : IsCompact {x | G x=0 ∧ f1 x=η}) :=
  let S : Set (P × E) := {x | G x=0 ∧ f1 x=η}
  let hs := CompactCircleSolutionQuotient.solution_set_invariant G f1 A hG hf1 η
  fun ε : ℝ =>
    let ht := CompactCircleSolutionQuotient.compact_radius_truncation S A hs
      (fun x => ‖u+x.2‖) (continuous_const.add continuous_snd).norm hr hcompact ε
    compact_subset_quotient_embedding S (S ∩ {x | ε ≤ ‖u+x.2‖})
      Set.inter_subset_left A h1 hm hs ht.2 hc hcompact ht.1
end IndexTheory.Index.InvariantQuotientEmbedding
#lint- only unusedArguments simpNF synTaut
