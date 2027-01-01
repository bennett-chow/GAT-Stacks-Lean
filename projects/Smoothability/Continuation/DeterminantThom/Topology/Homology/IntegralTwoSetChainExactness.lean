/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralTwoSetChainSequence

/-! # IntegralTwoSetChainExactness
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralTwoSetChainExactness
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralTwoSetChainSequence
universe u

/-- Equality of the two actual degreewise biproduct components detects equality. -/
theorem component_ext {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} (n : ℕ)
    (z w : (K ⊞ L).X n)
    (hfst : (biprod.fst : K ⊞ L ⟶ K).f n z = (biprod.fst : K ⊞ L ⟶ K).f n w)
    (hsnd : (biprod.snd : K ⊞ L ⟶ L).f n z = (biprod.snd : K ⊞ L ⟶ L).f n w) : z = w := by
  have hz := congrArg (fun f : (K ⊞ L).X n ⟶ (K ⊞ L).X n => f z)
    (HomologicalComplex.biprod_total_f K L n)
  have hw := congrArg (fun f : (K ⊞ L).X n ⟶ (K ⊞ L).X n => f w)
    (HomologicalComplex.biprod_total_f K L n)
  change (biprod.inl : K ⟶ K ⊞ L).f n ((biprod.fst : K ⊞ L ⟶ K).f n z) +
    (biprod.inr : L ⟶ K ⊞ L).f n ((biprod.snd : K ⊞ L ⟶ L).f n z) = z at hz
  change (biprod.inl : K ⟶ K ⊞ L).f n ((biprod.fst : K ⊞ L ⟶ K).f n w) +
    (biprod.inr : L ⟶ K ⊞ L).f n ((biprod.snd : K ⊞ L ⟶ L).f n w) = w at hw
  rw [hfst, hsnd] at hz
  exact hz.symm.trans hw

variable {X : Type u} [TopologicalSpace X]

/-- A cancelling pair of original carrier chains comes from a genuine
chain on the intersection, using the exact original support theorem. -/
theorem kernel_preimage (A B : Set X) (n : ℕ)
    (z : (integralSingularChains A ⊞ integralSingularChains B).X n)
    (hz : (sum A B).f n z = 0) :
    ∃ c : (integralSingularChains ↥(A ∩ B)).X n, (difference A B).f n c = z := by
  let a := (biprod.fst : integralSingularChains A ⊞ integralSingularChains B ⟶ _).f n z
  let b := (biprod.snd : integralSingularChains A ⊞ integralSingularChains B ⟶ _).f n z
  have hs := congrArg Subtype.val hz
  rw [sum_ambient] at hs
  change (integralSingularChainMap (singularSubspaceInclusion A)).f n a +
    (integralSingularChainMap (singularSubspaceInclusion B)).f n b = 0 at hs
  have hA : (integralSingularChainMap (singularSubspaceInclusion A)).f n a ∈
    integralSingularChainsIn n A := by
    rw [integralSingularChainsIn_eq_range]
    exact ⟨a, rfl⟩
  have hB : (integralSingularChainMap (singularSubspaceInclusion A)).f n a ∈
    integralSingularChainsIn n B := by
    rw [eq_neg_of_add_eq_zero_left hs]
    apply Submodule.neg_mem
    rw [integralSingularChainsIn_eq_range]
    exact ⟨b, rfl⟩
  have hAB : (integralSingularChainMap (singularSubspaceInclusion A)).f n a ∈
    integralSingularChainsIn n (A ∩ B) := by
    rw [integralSingularChainsIn_inter]
    exact ⟨hA, hB⟩
  let c := integralSingularChainRestriction n (A ∩ B)
    ⟨(integralSingularChainMap (singularSubspaceInclusion A)).f n a, hAB⟩
  have hc : (integralSingularChainMap (singularSubspaceInclusion (A ∩ B))).f n c =
      (integralSingularChainMap (singularSubspaceInclusion A)).f n a :=
    integralSingularChainRestriction_inclusion n (A ∩ B) _
  have hl : (left A B).f n c = a := by
    apply integralSingularChainInclusion_injective n A
    have h := congrArg (fun q : integralSingularChains ↥(A ∩ B) ⟶ integralSingularChains X =>
      q.f n c)
      (left_ambient A B)
    exact h.trans hc
  have hr : (right A B).f n c = -b := by
    apply integralSingularChainInclusion_injective n B
    rw [map_neg]
    have h := congrArg (fun q : integralSingularChains ↥(A ∩ B) ⟶ integralSingularChains X =>
      q.f n c)
      (right_ambient A B)
    exact (h.trans hc).trans (eq_neg_of_add_eq_zero_left hs)
  refine ⟨c, component_ext n _ _ ?_ ?_⟩
  · rw [difference_fst, hl]
  · rw [difference_snd, hr, neg_neg]

/-- The genuine original two-set chain sequence is degreewise short exact,
without a good-cover, contractibility, field-coefficient or splitting premise. -/
theorem shortExact (A B : Set X) : (sequence A B).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine
    { exact := (ShortComplex.moduleCat_exact_iff _).mpr (kernel_preimage A B n)
      mono_f := (ModuleCat.mono_iff_injective _).mpr (difference_injective A B n)
      epi_g := (ModuleCat.epi_iff_surjective _).mpr (sum_surjective A B n) }

end IndexTheory.Index.IntegralTwoSetChainExactness
