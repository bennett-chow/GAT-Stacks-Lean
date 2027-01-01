import IndexTheory.Index.UniversalCircleQuotient4
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CompactCircleSolutionQuotient
open Set Topology

/-- Restrict the given actual ambient Circle action to the literal invariant set. -/
abbrev invariantSetAction {X : Type*} (S : Set X) (A : Circle → X → X)
    (h1 : ∀ x, A 1 x=x) (hm : ∀ z t x, A (z*t) x=A z (A t x))
    (hs : ∀ z x, A z x ∈ S ↔ x ∈ S) : MulAction Circle S where
  smul z x := ⟨A z x.val,(hs z x.val).mpr x.property⟩
  one_smul x := Subtype.ext (h1 x.val)
  mul_smul z t x := Subtype.ext (hm z t x.val)

/-- Compactness and Hausdorff topology for the genuine orbit quotient of the
actual compact invariant subset. The original subset and quotient topologies
are used, including fixed points. Freeness is not needed. -/
theorem compact_invariant_quotient {X : Type*} [TopologicalSpace X] [T2Space X]
    (S : Set X) (A : Circle → X → X)
    (h1 : ∀ x, A 1 x=x) (hm : ∀ z t x, A (z*t) x=A z (A t x))
    (hs : ∀ z x, A z x ∈ S ↔ x ∈ S)
    (hc : Continuous (fun p : Circle × X => A p.1 p.2))
    (hcompact : IsCompact S) :
    letI a := invariantSetAction S A h1 hm hs
    (∀ z (x : S), (z • x).val=A z x.val) ∧
    ContinuousSMul Circle S ∧ ProperSMul Circle S ∧
    CompactSpace (UniversalCircleQuotient4.orbitQuotient a) ∧
    T2Space (UniversalCircleQuotient4.orbitQuotient a) ∧
    IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel Circle S)) ∧
    (∀ x y : S,
      Quotient.mk (MulAction.orbitRel Circle S) x =
        Quotient.mk (MulAction.orbitRel Circle S) y ↔
        ∃ z : Circle, A z y.val=x.val) := by
  let a := invariantSetAction S A h1 hm hs
  let := isCompact_iff_compactSpace.mp hcompact
  have hcont : ContinuousSMul Circle S := by
    constructor
    apply Continuous.subtype_mk
    exact hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let := hcont
  have hproper : ProperSMul Circle S := by
    constructor
    exact isProperMap_of_comp_of_t2 (continuous_smul.prodMk continuous_snd)
      continuous_snd isProperMap_snd_of_compactSpace
  let := hproper
  refine ⟨fun _ _ => rfl,hcont,hproper,inferInstance,inferInstance,
    MulAction.isOpenQuotientMap_quotientMk,?_⟩
  intro x y
  rw [Quotient.eq]
  change (∃ z : Circle, z • y=x) ↔ _
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,congrArg Subtype.val hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,Subtype.ext hz⟩

/-- Genuine Dirac equivariance and signed curvature invariance preserve the
entire solution fiber, including its physical-zero point. -/
theorem solution_set_invariant {X F Z : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (G : X → F) (f1 : X → Z) (A : Circle → X → X)
    (hG : ∀ z x, G (A z x)=(z : ℂ) • G x)
    (hf : ∀ z x, f1 (A z x)=f1 x) (η : Z) :
    ∀ z x, A z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η} := by
  intro z x
  change (G (A z x)=0 ∧ f1 (A z x)=η) ↔ _
  rw [hG,hf]
  simp only [smul_eq_zero,Circle.coe_ne_zero,false_or,mem_ofPred_eq]

/-- A continuous invariant radius cuts out an actual compact invariant exterior.
This supports compact truncation without presupposing an excision manifold. -/
theorem compact_radius_truncation {X : Type*} [TopologicalSpace X]
    (S : Set X) (A : Circle → X → X)
    (hs : ∀ z x, A z x ∈ S ↔ x ∈ S)
    (r : X → ℝ) (hr : Continuous r)
    (hi : ∀ z x, r (A z x)=r x)
    (hcompact : IsCompact S) (ε : ℝ) :
    IsCompact (S ∩ {x | ε ≤ r x}) ∧
    (∀ z x, A z x ∈ S ∩ {x | ε ≤ r x} ↔ x ∈ S ∩ {x | ε ≤ r x}) := by
  refine ⟨hcompact.inter_right (isClosed_le continuous_const hr),?_⟩
  intro z x
  change (A z x ∈ S ∧ ε ≤ r (A z x)) ↔ (x ∈ S ∧ ε ≤ r x)
  rw [hs,hi]

private theorem truncated_free {P E : Type*}
    [NormedAddCommGroup E]
    (S : Set (P × E)) (A : Circle → P × E → P × E) (u : E)
    (h1 : ∀ x, A 1 x=x) (hm : ∀ z t x, A (z*t) x=A z (A t x))
    (ε : ℝ) (hε : 0 < ε)
    (hs : ∀ z x, A z x ∈ S ∩ {x | ε ≤ ‖u+x.2‖} ↔
      x ∈ S ∩ {x | ε ≤ ‖u+x.2‖})
    (hf : ∀ z x, u+x.2≠0 → A z x=x → z=1) :
    letI := invariantSetAction (S ∩ {x | ε ≤ ‖u+x.2‖}) A h1 hm hs
    ∀ (z : Circle) (x : (S ∩ {x | ε ≤ ‖u+x.2‖} : Set (P × E))), z • x=x → z=1 := by
  intro z x hz
  apply hf z x.val ?_ (congrArg Subtype.val hz)
  intro hzero
  have hb : ε ≤ ‖u+x.val.2‖ := x.property.2
  rw [hzero,norm_zero] at hb
  exact (not_le_of_gt hε) hb

/-- The full actual solution quotient is compact Hausdorff. Every positive
physical-radius truncation has its genuine compact Hausdorff quotient and free
restricted action. All intermediate invariance is derived from the supplied
actual equation identities; no quotient manifold or boundary is assumed. -/
abbrev solution_quotients {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (G : P × E → F) (f1 : P × E → Z) (u : E)
    (A : Circle → P × E → P × E)
    (h1 : ∀ x, A 1 x=x) (hm : ∀ z t x, A (z*t) x=A z (A t x))
    (hc : Continuous (fun p : Circle × (P × E) => A p.1 p.2))
    (hG : ∀ z x, G (A z x)=(z : ℂ) • G x)
    (hf1 : ∀ z x, f1 (A z x)=f1 x)
    (hr : ∀ z x, ‖u+(A z x).2‖=‖u+x.2‖)
    (hfree : ∀ z x, u+x.2≠0 → A z x=x → z=1)
    (η : Z) (hcompact : IsCompact {x | G x=0 ∧ f1 x=η}) :=
  let S : Set (P × E) := {x | G x=0 ∧ f1 x=η}
  let hs := solution_set_invariant G f1 A hG hf1 η
  And.intro (compact_invariant_quotient S A h1 hm hs hc hcompact)
    (fun (ε : ℝ) (hε : 0 < ε) =>
      let ht := compact_radius_truncation S A hs (fun x => ‖u+x.2‖)
        (continuous_const.add continuous_snd).norm hr hcompact ε
      And.intro
        (compact_invariant_quotient (S ∩ {x | ε ≤ ‖u+x.2‖}) A h1 hm ht.2 hc ht.1)
        (truncated_free S A u h1 hm ε hε ht.2 hfree))
end IndexTheory.Index.CompactCircleSolutionQuotient
#lint- only unusedArguments simpNF synTaut
