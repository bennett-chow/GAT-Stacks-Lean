/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.TwoSetSmallChains
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # IntegralTwoSetChainSequence
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralTwoSetChainSequence
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Actual inclusions from the original intersection into its two carriers. -/
def left (A B : Set X) : integralSingularChains ↥(A ∩ B) ⟶ integralSingularChains A :=
  integralSingularChainMap ⟨fun x => ⟨x.val, x.property.1⟩, continuous_subtype_val.subtype_mk _⟩
def right (A B : Set X) : integralSingularChains ↥(A ∩ B) ⟶ integralSingularChains B :=
  integralSingularChainMap ⟨fun x => ⟨x.val, x.property.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem left_ambient (A B : Set X) :
    left A B ≫ integralSingularChainMap (singularSubspaceInclusion A) =
      integralSingularChainMap (singularSubspaceInclusion (A ∩ B)) := by
  rw [left, ← integralSingularChainMap_comp]
  rfl

theorem right_ambient (A B : Set X) :
    right A B ≫ integralSingularChainMap (singularSubspaceInclusion B) =
      integralSingularChainMap (singularSubspaceInclusion (A ∩ B)) := by
  rw [right, ← integralSingularChainMap_comp]
  rfl

/-- The original intersection maps with the usual opposite signs. -/
def difference (A B : Set X) :
    integralSingularChains ↥(A ∩ B) ⟶ integralSingularChains A ⊞ integralSingularChains B :=
  biprod.lift (left A B) (-right A B)

/-- Sum of the genuine carrier inclusions into the actual two-set small complex. -/
def sum (A B : Set X) :
    integralSingularChains A ⊞ integralSingularChains B ⟶ integralSingularSmallComplex
      (twoSetCover A B) :=
  biprod.desc (integralSingularChainToSmall (twoSetCover A B) false)
    (integralSingularChainToSmall (twoSetCover A B) true)

theorem difference_sum (A B : Set X) : difference A B ≫ sum A B = 0 := by
  apply (cancel_mono (integralSingularSmallInclusion (twoSetCover A B))).mp
  rw [zero_comp]
  change (biprod.lift (left A B) (-right A B) ≫
    biprod.desc (integralSingularChainToSmall (twoSetCover A B) false)
      (integralSingularChainToSmall (twoSetCover A B) true)) ≫ _ = 0
  rw [biprod.lift_desc, Preadditive.add_comp, Category.assoc, Category.assoc,
    integralSingularChainToSmall_inclusion, integralSingularChainToSmall_inclusion]
  change left A B ≫ integralSingularChainMap (singularSubspaceInclusion A) +
    (-right A B) ≫ integralSingularChainMap (singularSubspaceInclusion B) = 0
  rw [Preadditive.neg_comp, left_ambient, right_ambient, add_neg_cancel]


/-- The genuine original-chain Mayer–Vietoris short complex. -/
def sequence (A B : Set X) : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (difference A B) (sum A B) (difference_sum A B)

theorem difference_fst (A B : Set X) (n : ℕ) (c : (integralSingularChains ↥(A ∩ B)).X n) :
    (biprod.fst : integralSingularChains A ⊞ integralSingularChains B ⟶ _).f n
      ((difference A B).f n c) = (left A B).f n c :=
  congrArg (fun q : integralSingularChains ↥(A ∩ B) ⟶ integralSingularChains A => q.f n c)
    (biprod.lift_fst _ _)

theorem difference_snd (A B : Set X) (n : ℕ) (c : (integralSingularChains ↥(A ∩ B)).X n) :
    (biprod.snd : integralSingularChains A ⊞ integralSingularChains B ⟶ _).f n
      ((difference A B).f n c) = -(right A B).f n c :=
  congrArg (fun q : integralSingularChains ↥(A ∩ B) ⟶ integralSingularChains B => q.f n c)
    (biprod.lift_snd _ _)

theorem sum_ambient (A B : Set X) (n : ℕ)
    (z : (integralSingularChains A ⊞ integralSingularChains B).X n) :
    ((sum A B).f n z).val =
      (integralSingularChainMap (singularSubspaceInclusion A)).f n
        ((biprod.fst : integralSingularChains A ⊞ integralSingularChains B ⟶ _).f n z) +
      (integralSingularChainMap (singularSubspaceInclusion B)).f n
        ((biprod.snd : integralSingularChains A ⊞ integralSingularChains B ⟶ _).f n z) := by
  have h : sum A B ≫ integralSingularSmallInclusion (twoSetCover A B) =
      biprod.fst ≫ integralSingularChainMap (singularSubspaceInclusion A) +
        biprod.snd ≫ integralSingularChainMap (singularSubspaceInclusion B) := by
    rw [sum, biprod.desc_eq, Preadditive.add_comp, Category.assoc, Category.assoc,
      integralSingularChainToSmall_inclusion, integralSingularChainToSmall_inclusion]
    rfl
  exact congrArg (fun q : integralSingularChains A ⊞ integralSingularChains B ⟶
    integralSingularChains X => q.f n z) h

/-- Degreewise monicity follows from the actual original intersection inclusion. -/
theorem difference_injective (A B : Set X) (n : ℕ) :
    Function.Injective ((difference A B).f n) := by
  intro c d h
  have hfst := congrArg (fun z =>
    (biprod.fst : integralSingularChains A ⊞ integralSingularChains B ⟶ _).f n z) h
  rw [difference_fst, difference_fst] at hfst
  apply integralSingularChainInclusion_injective n (A ∩ B)
  have hc := congrArg (fun q : integralSingularChains ↥(A ∩ B) ⟶ integralSingularChains X =>
    q.f n c)
    (left_ambient A B)
  have hd := congrArg (fun q : integralSingularChains ↥(A ∩ B) ⟶ integralSingularChains X =>
    q.f n d)
    (left_ambient A B)
  rw [← hc, ← hd]
  exact congrArg (fun a => (integralSingularChainMap (singularSubspaceInclusion A)).f n a) hfst

/-- Every actual small chain is the sum of chains on the two original subspaces. -/
theorem sum_surjective (A B : Set X) (n : ℕ) : Function.Surjective ((sum A B).f n) := by
  intro c
  obtain ⟨a, b, hab⟩ := integralSingularTwoSetSmallChains_decompose n A B c
  refine ⟨(biprod.inl : integralSingularChains A ⟶ integralSingularChains A ⊞
    integralSingularChains B).f n a +
    (biprod.inr : integralSingularChains B ⟶ integralSingularChains A ⊞ integralSingularChains
      B).f n b, ?_⟩
  apply Subtype.ext
  rw [map_add]
  have ha := congrArg (fun q : integralSingularChains A ⟶ integralSingularSmallComplex
    (twoSetCover A B) => q.f n a)
    (biprod.inl_desc (integralSingularChainToSmall (twoSetCover A B) false)
      (integralSingularChainToSmall (twoSetCover A B) true))
  have hb := congrArg (fun q : integralSingularChains B ⟶ integralSingularSmallComplex
    (twoSetCover A B) => q.f n b)
    (biprod.inr_desc (integralSingularChainToSmall (twoSetCover A B) false)
      (integralSingularChainToSmall (twoSetCover A B) true))
  change ((sum A B).f n ((biprod.inl : integralSingularChains A ⟶ _).f n a)).val +
    ((sum A B).f n ((biprod.inr : integralSingularChains B ⟶ _).f n b)).val = c.val
  rw [show (sum A B).f n ((biprod.inl : integralSingularChains A ⟶ _).f n a) = _ from ha,
    show (sum A B).f n ((biprod.inr : integralSingularChains B ⟶ _).f n b) = _ from hb]
  exact hab

end IndexTheory.Index.IntegralTwoSetChainSequence
