/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Exact.Basic

/-!
# Pure subgroups and split exact sequences of abelian groups

Purity is the root-solvability condition for every integer modulus. A surjection
with pure kernel splits when its target is finitely generated; no finite-generation
assumption on the source or kernel is needed. The split exact sequence corollary
retains the prescribed inclusion and quotient maps.
-/

open scoped DirectSum

namespace AddSubgroup

variable {G : Type*} [AddCommGroup G]

/-- Purity means every multiple lying in the subgroup has a root in it. -/
def IsPure (H : AddSubgroup G) : Prop :=
  ∀ (n : ℕ) (x : G), n • x ∈ H → ∃ y : H, n • (y : G) = n • x

/-- The root definition of purity is equivalent to `H ∩ nG = nH` for every natural `n`. -/
theorem isPure_iff_inf_range_nsmul_eq_map (H : AddSubgroup G) :
    H.IsPure ↔ ∀ n : ℕ,
      H ⊓ (nsmulAddMonoidHom (α := G) n).range = H.map (nsmulAddMonoidHom n) := by
  constructor
  · intro hp n
    apply le_antisymm
    · rintro x ⟨hx, y, rfl⟩
      obtain ⟨z, hz⟩ := hp n y hx
      exact ⟨z, z.property, hz⟩
    · rintro x ⟨y, hy, rfl⟩
      exact ⟨H.nsmul_mem hy n, ⟨y, rfl⟩⟩
  · intro h n x hx
    have hm : n • x ∈ H ⊓ (nsmulAddMonoidHom (α := G) n).range := ⟨hx, x, rfl⟩
    rw [h n] at hm
    obtain ⟨y, hy, he⟩ := hm
    exact ⟨⟨y, hy⟩, he⟩


end AddSubgroup

namespace AddMonoidHom

variable {B C : Type*} [AddCommGroup B] [AddCommGroup C]

variable {A : Type*} [AddCommGroup A]

/-- An injective homomorphism has pure image exactly when its reductions modulo all
natural numbers are injective. The reductions are induced by the given homomorphism. -/
theorem isPure_range_iff_injective_quotient_nsmul (f : A →+ B) (hf : Function.Injective f) :
    f.range.IsPure ↔ ∀ n : ℕ, Function.Injective
      (QuotientAddGroup.map (nsmulAddMonoidHom (α := A) n).range
        (nsmulAddMonoidHom (α := B) n).range f (by
          rintro x ⟨y, rfl⟩
          exact ⟨f y, (f.map_nsmul n y).symm⟩)) := by
  constructor
  · intro hp n
    apply (injective_iff_map_eq_zero _).mpr
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hx : f x ∈ (nsmulAddMonoidHom (α := B) n).range :=
      (QuotientAddGroup.eq_zero_iff (f x)).mp hq
    obtain ⟨b, hb⟩ := hx
    have hb' : n • b = f x := hb
    have hnb : n • b ∈ f.range := by rw [hb']; exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hp n b hnb
    obtain ⟨a, ha⟩ := y.property
    apply (QuotientAddGroup.eq_zero_iff x).mpr
    refine ⟨a, hf ?_⟩
    change f (n • a) = f x
    rw [map_nsmul, ha, hy, hb']
  · intro h n b hb
    obtain ⟨a, ha⟩ := hb
    have hx : (QuotientAddGroup.mk a : A ⧸ (nsmulAddMonoidHom n).range) = 0 := by
      apply h n
      rw [map_zero]
      change (QuotientAddGroup.mk (f a) : B ⧸ (nsmulAddMonoidHom n).range) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨b, ha.symm⟩
    obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff a).mp hx
    refine ⟨⟨f y, y, rfl⟩, ?_⟩
    change n • f y = n • b
    rw [← map_nsmul, ← ha]
    exact congrArg f hy

private theorem lift_zmod_of_isPure_ker (f : B →+ C) (hf : Function.Surjective f)
    (hp : f.ker.IsPure) (n : ℕ) (g : ZMod n →+ C) :
    ∃ s : ZMod n →+ B, f.comp s = g := by
  obtain ⟨b, hb⟩ := hf (g 1)
  have hn : n • b ∈ f.ker := by
    change f (n • b) = 0
    rw [map_nsmul, hb, ← map_nsmul]
    simp [nsmul_eq_mul]
  obtain ⟨y, hy⟩ := hp n b hn
  have hzero : (n : ℤ) • (b - y) = 0 := by
    simpa only [natCast_zsmul, nsmul_sub, sub_eq_zero] using hy.symm
  let s : ZMod n →+ B := ZMod.lift n ⟨zmultiplesHom B (b - y), hzero⟩
  refine ⟨s, ?_⟩
  ext x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  simp only [comp_apply, s, ZMod.lift_coe, zmultiplesHom_apply, map_zsmul, map_sub]
  have hy0 : f y = 0 := y.property
  rw [hy0, sub_zero, hb]
  simpa using (g.map_zsmul z (1 : ZMod n)).symm

/-- A surjection onto a finitely generated abelian group splits if its kernel is pure. -/
theorem exists_rightInverse_of_fg_of_isPure_ker [AddGroup.FG C]
    (f : B →+ C) (hf : Function.Surjective f) (hp : f.ker.IsPure) :
    ∃ s : C →+ B, f.comp s = AddMonoidHom.id C := by
  classical
  obtain ⟨n, ι, hi, p, _, e, ⟨v⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod C
  let T := ⨁ i : ι, ZMod (p i ^ e i)
  let g₀ : (Fin n →₀ ℤ) →+ C :=
    v.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ T)
  obtain ⟨s₀, hs₀⟩ := Module.projective_lifting_property f.toIntLinearMap
    g₀.toIntLinearMap hf
  have hs₀' : f.comp s₀.toAddMonoidHom = g₀ :=
    congrArg LinearMap.toAddMonoidHom hs₀
  let g₁ : T →+ C := v.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ T)
  choose s hs using fun i => lift_zmod_of_isPure_ker f hf hp (p i ^ e i)
    (g₁.comp (DirectSum.of (fun i => ZMod (p i ^ e i)) i))
  let s₁ : T →+ B := DirectSum.toAddMonoid s
  have hs₁ : f.comp s₁ = g₁ := by
    apply DirectSum.addHom_ext
    intro i x
    simpa only [comp_apply, s₁, DirectSum.toAddMonoid_of] using DFunLike.congr_fun (hs i) x
  let t := s₀.toAddMonoidHom.coprod s₁
  have ht : f.comp t = v.symm.toAddMonoidHom := by
    ext ⟨x, y⟩
    change f (s₀ x + s₁ y) = v.symm (x, y)
    rw [map_add]
    change (f.comp s₀.toAddMonoidHom) x + (f.comp s₁) y = _
    rw [hs₀', hs₁]
    change v.symm (x, 0) + v.symm (0, y) = v.symm (x, y)
    rw [← map_add]
    simp
  refine ⟨t.comp v.toAddMonoidHom, ?_⟩
  ext x
  exact (DFunLike.congr_fun ht (v x)).trans (v.symm_apply_apply x)

/-- Pure short exact sequences with finitely generated quotient split, respecting both maps. -/
theorem exists_addEquiv_prod_of_exact_of_isPure_range
    {K : Type*} [AddCommGroup K] [AddGroup.FG C]
    (i : K →+ B) (f : B →+ C) (hi : Function.Injective i)
    (hf : Function.Surjective f) (h : Function.Exact i f) (hp : i.range.IsPure) :
    ∃ e : B ≃+ K × C, (∀ k, e (i k) = (k, 0)) ∧ ∀ b, (e b).2 = f b := by
  have hp' : f.ker.IsPure := by rwa [AddMonoidHom.exact_iff.mp h]
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_fg_of_isPure_ker hf hp'
  have h' : Function.Exact i.toIntLinearMap f.toIntLinearMap := h
  have hs' : f.toIntLinearMap.comp s.toIntLinearMap = LinearMap.id :=
    congrArg AddMonoidHom.toIntLinearMap hs
  obtain ⟨e, he₁, he₂⟩ := h'.splitSurjectiveEquiv hi ⟨s.toIntLinearMap, hs'⟩
  refine ⟨e.toAddEquiv, ?_, ?_⟩
  · intro k
    exact (congrArg e (LinearMap.congr_fun he₁ k)).trans (e.apply_symm_apply (k, 0))
  · intro b
    exact (LinearMap.congr_fun he₂ b).symm

end AddMonoidHom

namespace AddSubgroup

variable {G : Type*} [AddCommGroup G]

/-- Purity is exactly injectivity of the natural reduction maps `H/nH → G/nG`. -/
theorem isPure_iff_injective_quotient_nsmul (H : AddSubgroup G) :
    H.IsPure ↔ ∀ n : ℕ, Function.Injective
      (QuotientAddGroup.map (nsmulAddMonoidHom (α := H) n).range
        (nsmulAddMonoidHom (α := G) n).range H.subtype (by
          rintro x ⟨y, rfl⟩
          exact ⟨(y : G), rfl⟩)) := by
  simpa only [AddSubgroup.range_subtype] using
    H.subtype.isPure_range_iff_injective_quotient_nsmul H.subtype_injective

end AddSubgroup
