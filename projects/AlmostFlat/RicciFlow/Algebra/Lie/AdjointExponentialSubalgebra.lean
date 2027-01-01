/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.NilpotentAdjointHull

/-! # Restricting adjoint exponentials to a generated Lie subalgebra

Restriction uses the inherited inner-product core and the actual action of the
ambient generated group. Its invariance is proved from adjoint exponentials;
it is not an additional hypothesis on a logarithmic hull.
-/

noncomputable section
namespace LieSubalgebra
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [c : InnerProductSpace.Core ℝ L]

/-- The inner product inherited by a Lie subalgebra from the ambient core. -/
@[instance_reducible]
def restrictInnerProductCore (S : LieSubalgebra ℝ L) : InnerProductSpace.Core ℝ S where
  inner x y := c.inner x.val y.val
  conj_inner_symm x y := c.conj_inner_symm x.val y.val
  re_inner_nonneg x := c.re_inner_nonneg x.val
  add_left x y z := c.add_left x.val y.val z.val
  smul_left x y r := c.smul_left x.val y.val r
  definite x hx := Subtype.ext (c.definite x.val hx)

attribute [local instance] restrictInnerProductCore InnerProductSpace.Core.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
private local instance : NormedSpace ℝ L := InnerProductSpace.toNormedSpace
private local instance (S : LieSubalgebra ℝ L) : NormedAddCommGroup S :=
  S.restrictInnerProductCore.toNormedAddCommGroup
private local instance (S : LieSubalgebra ℝ L) : MetricSpace S :=
  S.restrictInnerProductCore.toNormedAddCommGroup.toMetricSpace
private local instance (S : LieSubalgebra ℝ L) : UniformSpace S :=
  S.restrictInnerProductCore.toNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace
private local instance (S : LieSubalgebra ℝ L) : TopologicalSpace S :=
  S.restrictInnerProductCore.toNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace
    |>.toTopologicalSpace
private local instance (S : LieSubalgebra ℝ L) : InnerProductSpace ℝ S :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ S)
private local instance (S : LieSubalgebra ℝ L) : NormedSpace ℝ S := InnerProductSpace.toNormedSpace

/-- Exponentiating the adjoint of an element of a Lie subalgebra preserves that
subalgebra; this follows from the actual inclusion intertwining exponentials. -/
theorem exp_continuousAdjoint_mem (S : LieSubalgebra ℝ L) {x y : L}
    (hx : x ∈ S) (hy : y ∈ S) : NormedSpace.exp (LieAlgebra.continuousAdjoint x) y ∈ S := by
  have h := S.incl.map_exp_continuousAdjoint (⟨x, hx⟩ : S) (⟨y, hy⟩ : S)
  exact h ▸ (NormedSpace.exp (LieAlgebra.continuousAdjoint (⟨x, hx⟩ : S))
    (⟨y, hy⟩ : S)).property

/-- Every element of the ambient adjoint-exponential subgroup, and its inverse,
preserves the subalgebra containing the generating vectors. -/
theorem adjointExpSubgroup_preserves (S : LieSubalgebra ℝ L) {A : Set L}
    (hA : A ⊆ S) {u : (L →L[ℝ] L)ˣ} (hu : u ∈ LieAlgebra.adjointExpSubgroup A) :
    (∀ x ∈ S, (u : L →L[ℝ] L) x ∈ S) ∧
      (∀ x ∈ S, (↑(u⁻¹) : L →L[ℝ] L) x ∈ S) := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    constructor
    · exact fun y hy => S.exp_continuousAdjoint_mem (hA hx) hy
    · intro y hy
      have h := S.exp_continuousAdjoint_mem (S.neg_mem (hA hx)) hy
      change NormedSpace.exp (-LieAlgebra.continuousAdjoint x) y ∈ S
      simpa only [map_neg] using h
  | one => constructor <;> intro x hx <;> exact hx
  | mul u v hu hv ihu ihv =>
    constructor
    · exact fun x hx => ihu.1 _ (ihv.1 x hx)
    · intro x hx
      change (↑((u * v)⁻¹) : L →L[ℝ] L) x ∈ S
      rw [mul_inv_rev]
      exact ihv.2 _ (ihu.2 x hx)
  | inv u hu ih =>
    constructor
    · exact ih.2
    · simpa only [inv_inv] using ih.1

/-- The actual restriction of an element of the adjoint-exponential subgroup. -/
def adjointExpRestrictLieEquiv (S : LieSubalgebra ℝ L) {A : Set L} (hA : A ⊆ S)
    (u : LieAlgebra.adjointExpSubgroup A) : S ≃ₗ⁅ℝ⁆ S where
  toFun x := ⟨(u.val : L →L[ℝ] L) x.val, (S.adjointExpSubgroup_preserves hA u.property).1
    x.val x.property⟩
  map_add' x y := Subtype.ext ((u.val : L →L[ℝ] L).map_add x.val y.val)
  map_smul' r x := Subtype.ext ((u.val : L →L[ℝ] L).map_smul r x.val)
  map_lie' := Subtype.ext (LieAlgebra.adjointExpSubgroup_map_lie u.property _ _)
  invFun x := ⟨(↑(u.val⁻¹) : L →L[ℝ] L) x.val,
    (S.adjointExpSubgroup_preserves hA u.property).2 x.val x.property⟩
  left_inv x := Subtype.ext ((ContinuousLinearEquiv.ofUnit u.val).left_inv x.val)
  right_inv x := Subtype.ext ((ContinuousLinearEquiv.ofUnit u.val).right_inv x.val)

/-- Restriction of the ambient generated group to a containing Lie subalgebra. -/
def adjointExpRestrictHom (S : LieSubalgebra ℝ L) {A : Set L} (hA : A ⊆ S) :
    LieAlgebra.adjointExpSubgroup A →* (S →L[ℝ] S)ˣ where
  toFun u := (S.adjointExpRestrictLieEquiv hA u).toLinearEquiv.toContinuousLinearEquiv.toUnit
  map_one' := by apply Units.ext; ext x; rfl
  map_mul' u v := by apply Units.ext; ext x; rfl

/-- Restriction sends each ambient generator to the adjoint exponential of the
same vector inside the Lie subalgebra. -/
theorem adjointExpRestrictHom_generator (S : LieSubalgebra ℝ L) {A : Set L}
    (hA : A ⊆ S) {x : L} (hx : x ∈ A) :
    S.adjointExpRestrictHom hA ⟨LieAlgebra.adjointExpUnit x, LieAlgebra.adjointExpUnit_mem hx⟩ =
      LieAlgebra.adjointExpUnit (⟨x, hA hx⟩ : S) := by
  apply Units.ext
  ext y
  exact (S.incl.map_exp_continuousAdjoint (⟨x, hA hx⟩ : S) y).symm

/-- The restriction action has exactly the group generated by the corresponding
adjoint exponentials in the subalgebra as its image. -/
theorem adjointExpRestrictHom_range (S : LieSubalgebra ℝ L) {A : Set L} (hA : A ⊆ S) :
    (S.adjointExpRestrictHom hA).range =
      LieAlgebra.adjointExpSubgroup (((↑) : S → L) ⁻¹' A) := by
  let T := LieAlgebra.adjointExpUnit '' A
  have htop : Subgroup.closure
      (((↑) : LieAlgebra.adjointExpSubgroup A → (L →L[ℝ] L)ˣ) ⁻¹' T) = ⊤ :=
    Subgroup.closure_closure_coe_preimage
  rw [MonoidHom.range_eq_map, ← htop, MonoidHom.map_closure]
  apply congrArg Subgroup.closure
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, hx, hxu⟩ := hu
    have he : u = ⟨LieAlgebra.adjointExpUnit x, LieAlgebra.adjointExpUnit_mem hx⟩ :=
      Subtype.ext hxu.symm
    rw [he, S.adjointExpRestrictHom_generator hA hx]
    exact ⟨⟨x, hA hx⟩, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨LieAlgebra.adjointExpUnit x.val, LieAlgebra.adjointExpUnit_mem hx⟩,
      ⟨x.val, hx, rfl⟩, S.adjointExpRestrictHom_generator hA hx⟩

/-- Nilpotence of the ambient generated group passes to its actual restriction. -/
theorem nilpotent_adjointExpSubgroup_restrict (S : LieSubalgebra ℝ L) {A : Set L}
    (hA : A ⊆ S) [Group.IsNilpotent (LieAlgebra.adjointExpSubgroup A)] :
    Group.IsNilpotent (LieAlgebra.adjointExpSubgroup (((↑) : S → L) ⁻¹' A)) := by
  have h := Group.nilpotent_of_surjective (S.adjointExpRestrictHom hA).rangeRestrict
    (S.adjointExpRestrictHom hA).rangeRestrict_surjective
  rwa [S.adjointExpRestrictHom_range hA] at h

/-- Small vectors whose ambient adjoint exponentials generate a nilpotent group
generate a nilpotent Lie subalgebra. The vectors need not generate the ambient
Lie algebra. The inherited metric and the restriction action are constructed. -/
theorem isNilpotent_lieSpan_of_nilpotent_adjointExpSubgroup {n : ℕ}
    (hdim : Module.finrank ℝ L ≤ n) {κ : ℝ} (hκ : 0 ≤ κ)
    (hbracket : ∀ x y : L, ‖⁅x, y⁆‖ ≤ κ * ‖x‖ * ‖y‖) (A : Set L)
    (hsmall : ∀ x ∈ A, κ * ‖x‖ < InnerProductSpace.operatorExpRadius n)
    [Group.IsNilpotent (LieAlgebra.adjointExpSubgroup A)] :
    LieRing.IsNilpotent (LieSubalgebra.lieSpan ℝ L A) := by
  let S := LieSubalgebra.lieSpan ℝ L A
  have hA : A ⊆ S := LieSubalgebra.subset_lieSpan
  have : Group.IsNilpotent (LieAlgebra.adjointExpSubgroup (((↑) : S → L) ⁻¹' A)) :=
    S.nilpotent_adjointExpSubgroup_restrict hA
  apply LieAlgebra.isNilpotent_of_nilpotent_adjointExpSubgroup
    (L := S) (n := n) (κ := κ) ((Submodule.finrank_le S.toSubmodule).trans hdim) hκ
    (fun x y => hbracket x.val y.val) (((↑) : S → L) ⁻¹' A)
    LieSubalgebra.lieSpan_lieSpan_coe_preimage
  exact fun x hx => hsmall x.val hx

end LieSubalgebra
