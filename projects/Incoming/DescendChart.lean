/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import AdaptedWeight

/-! # Descend the incoming coordinates at a point of the isomorphism open

Choose all the target germs at one point. On a common patch the equality
of two regular functions follows from equality in the function field.
The determinant of the coordinate map is unchanged.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

open private original_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

/-- The map on the original stalk is onto at every point above O. -/
theorem onto_over_open {X Y : Scheme.{0}} (p : X ⟶ Y) (O : Y.Opens)
    [IsIso (p ∣_ O)] (x : X) (hx : p x ∈ O) : Function.Surjective (p.stalkMap x) := by
  have : IsIso (p.stalkMap x) := original_iso p O ⟨x, hx⟩
  exact (ConcreteCategory.bijective_of_isIso (p.stalkMap x)).surjective

variable {X Y : Scheme.{0}} [IsIntegral X]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

/-- A tuple in one stalk can be represented in a single neighborhood. -/
theorem tuple_germs {ι : Type*} [Finite ι] (y : Y) (t : ι → Y.presheaf.stalk y) :
    ∃ (U : Y.Opens) (hy : y ∈ U) (g : ι → Γ(Y, U)),
      ∀ l, Y.presheaf.germ U y hy (g l) = t l := by
  choose W hw v hv using fun l => Y.presheaf.exists_germ_eq (t l)
  have hm : ∀ᶠ z in 𝓝 y, ∀ l, z ∈ W l :=
    eventually_all.mpr fun l => (W l).isOpen.eventually_mem (hw l)
  obtain ⟨U, hu, ho, hy⟩ := mem_nhds_iff.mp hm
  let D : Y.Opens := ⟨U, ho⟩
  let i (l : ι) : D ⟶ W l := homOfLE (fun _ h => hu h l)
  refine ⟨D, hy, fun l => Y.presheaf.map (i l).op (v l), fun l => ?_⟩
  rw [Y.presheaf.germ_res_apply]
  exact hv l

private theorem same_germ {U W : X.Opens} {x : X} (hx : x ∈ U) (hx' : x ∈ W)
    {s : Γ(X, U)} {t : Γ(X, W)}
    (h : X.presheaf.germ U x hx s = X.presheaf.germ W x hx' t)
    (y : X) (hy : y ∈ U) (hy' : y ∈ W) :
    X.presheaf.germ U y hy s = X.presheaf.germ W y hy' t := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : Nonempty W := ⟨⟨x, hx'⟩⟩
  apply IsFractionRing.injective _ X.functionField
  have eq := congrArg (algebraMap (X.presheaf.stalk x) X.functionField) h
  rw [X.algebraMap_germ_eq_germToFunctionField hx,
    X.algebraMap_germ_eq_germToFunctionField hx'] at eq
  rw [X.algebraMap_germ_eq_germToFunctionField hy,
    X.algebraMap_germ_eq_germToFunctionField hy']
  exact eq

/-- No separate immersion assumption on the target is needed here. -/
theorem descend_chart (p : X ⟶ Y) (a : V → (Sℂ ⟶ X))
    (ha : Continuous (fun i => a i pt)) {i : V}
    (hp : Function.Surjective (p.stalkMap (a i pt)))
    {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F} (c : KltChart a E i) :
    Nonempty (KltChart (fun j => a j ≫ p) E i) := by
  choose t ht using fun l => hp (X.presheaf.germ c.patch (a i pt) c.mem (c.sections l))
  obtain ⟨U, hx, g, hg⟩ := tuple_germs (Y := Y) (p (a i pt)) t
  have h (l) : X.presheaf.germ (p ⁻¹ᵁ U) (a i pt) hx (p.app U (g l)) =
      X.presheaf.germ c.patch (a i pt) c.mem (c.sections l) := by
    rw [← p.germ_stalkMap_apply U (a i pt) hx (g l), hg, ht]
  refine ⟨⟨U, hx, g, c.ψ, ?_, c.nonsingular⟩⟩
  filter_upwards [c.germ,
    ha.continuousAt.eventually ((p ⁻¹ᵁ U).isOpen.eventually_mem (x := a i pt) hx)] with j hj hy
  obtain ⟨hy', hh⟩ := hj
  refine ⟨hy, fun l => (hh l).trans ?_⟩
  have he := same_germ (X := X) (U := p ⁻¹ᵁ U) (x := a i pt) hx c.mem (h l)
    (a j pt) hy hy'
  have hm := p.germ_stalkMap_apply U (a j pt) hy (g l)
  exact (congrArg (nativeDiscPointEvaluation (a j)) (hm.trans he).symm).trans
    (ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp (a j) p)
      (Y.presheaf.germ U _ hy (g l))).symm

end MMPCheck.Projective
end
