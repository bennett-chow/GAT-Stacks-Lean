/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleHomology
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-! # Original point classes generate singular homology in degree zero

No local connectedness or path-connectedness assumption is needed. In degree zero every chain
is a cycle, and the original singular vertices generate the chain module. Naturality then
expresses generation by the actual maps from the one-point space.
-/

public section

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open scoped Simplicial
noncomputable section
namespace Smoothability
variable (k : Type) [CommRing k] (X : TopCat.{0})
local notation "Rₖ" => ModuleCat.of k k

/-- The class of an original point with arbitrary coefficients. -/
@[expose] def singularHomologyZeroPoint (x : X) : Rₖ ⟶ singularModuleHomology k 0 X :=
  (TopCat.toSSet.obj X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x) ≫
    inv (((TopCat.toSSet.obj X).chainComplex Rₖ).iCycles 0) ≫
      ((TopCat.toSSet.obj X).chainComplex Rₖ).homologyπ 0

/-- Every linear map out of H₀ is determined by its values on the original point classes. -/
theorem singularModuleHomology_zero_hom_ext (V : ModuleCat.{0} k)
    (f g : singularModuleHomology k 0 X ⟶ V)
    (h : ∀ x : X, singularHomologyZeroPoint k X x ≫ f =
      singularHomologyZeroPoint k X x ≫ g) : f = g := by
  change (((TopCat.toSSet.obj X).chainComplex Rₖ).homology 0 ⟶ V) at f g
  apply (cancel_epi (((TopCat.toSSet.obj X).chainComplex Rₖ).homologyπ 0)).mp
  apply (cancel_epi (inv (((TopCat.toSSet.obj X).chainComplex Rₖ).iCycles 0))).mp
  apply SSet.chainComplex_hom_ext
  intro σ
  have hx := h (TopCat.toSSetObj₀Equiv σ)
  unfold singularHomologyZeroPoint at hx
  rw [Equiv.symm_apply_apply] at hx
  change ((TopCat.toSSet.obj X).ιChainComplex σ ≫
    inv (((TopCat.toSSet.obj X).chainComplex Rₖ).iCycles 0) ≫
      ((TopCat.toSSet.obj X).chainComplex Rₖ).homologyπ 0) ≫ f =
    ((TopCat.toSSet.obj X).ιChainComplex σ ≫
      inv (((TopCat.toSSet.obj X).chainComplex Rₖ).iCycles 0) ≫
        ((TopCat.toSSet.obj X).chainComplex Rₖ).homologyπ 0) ≫ g at hx
  simpa only [Category.assoc] using hx

/-- Original point classes are natural under continuous maps. -/
theorem singularHomologyZeroPoint_naturality {Y : TopCat.{0}} (f : X ⟶ Y) (x : X) :
    singularHomologyZeroPoint k X x ≫
        ((singularHomologyFunctor (ModuleCat.{0} k) 0).obj Rₖ).map f =
      singularHomologyZeroPoint k Y (f x) := by
  let c := SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ
  have hi : inv (((TopCat.toSSet.obj X).chainComplex Rₖ).iCycles 0) ≫ cyclesMap c 0 =
      c.f 0 ≫ inv (((TopCat.toSSet.obj Y).chainComplex Rₖ).iCycles 0) := by
    apply (cancel_mono (((TopCat.toSSet.obj Y).chainComplex Rₖ).iCycles 0)).mp
    simp only [Category.assoc, cyclesMap_i, IsIso.inv_hom_id, Category.comp_id,
      IsIso.inv_hom_id_assoc]
  unfold singularHomologyZeroPoint
  change (TopCat.toSSet.obj X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x) ≫
    inv (((TopCat.toSSet.obj X).chainComplex Rₖ).iCycles 0) ≫
      ((TopCat.toSSet.obj X).chainComplex Rₖ).homologyπ 0 ≫ homologyMap c 0 = _
  rw [homologyπ_naturality, ← Category.assoc (inv _) _, hi,
    Category.assoc, ← Category.assoc]
  rw [SSet.ι_chainComplexMap_f]
  rw [TauCeti.TopCat.toSSet_map_app_toSSetObj₀Equiv_symm]
  rfl

/-- The actual map selecting a point, from the one-point space. -/
@[expose] def singularPointMap (x : X) : TopCat.of PUnit ⟶ X :=
  TopCat.ofHom (ContinuousMap.const PUnit x)

/-- Maps from the homology of the one-point space jointly detect maps out of H₀(X). -/
theorem singularModuleHomology_zero_pointMap_hom_ext (V : ModuleCat.{0} k)
    (f g : singularModuleHomology k 0 X ⟶ V)
    (h : ∀ x : X,
      ((singularHomologyFunctor (ModuleCat.{0} k) 0).obj Rₖ).map (singularPointMap X x) ≫ f =
      ((singularHomologyFunctor (ModuleCat.{0} k) 0).obj Rₖ).map (singularPointMap X x) ≫ g) :
    f = g := by
  apply singularModuleHomology_zero_hom_ext k X V f g
  intro x
  have hn := singularHomologyZeroPoint_naturality k (TopCat.of PUnit)
    (singularPointMap X x) PUnit.unit
  change singularHomologyZeroPoint k (TopCat.of PUnit) PUnit.unit ≫
    ((singularHomologyFunctor (ModuleCat.{0} k) 0).obj Rₖ).map (singularPointMap X x) =
      singularHomologyZeroPoint k X x at hn
  rw [← hn, Category.assoc, Category.assoc, h x]

end Smoothability
