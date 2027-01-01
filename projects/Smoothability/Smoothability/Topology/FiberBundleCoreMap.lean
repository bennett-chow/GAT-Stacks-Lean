/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.FiberBundle.Basic
public import Smoothability.Topology.CoveringProduct
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Continuous maps induced by compatible fibre-bundle cores

A continuous map of model fibres which intertwines the actual transition functions gives
a continuous map over the original base. Its local coordinate equation remains public.
-/

public section
open Bundle Set Filter
open scoped Topology

namespace Smoothability
variable {ι B F H : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace H]
  (Z : FiberBundleCore ι B F) (W : FiberBundleCore ι B H)
  (hbase : W.baseSet = Z.baseSet) (hindex : W.indexAt = Z.indexAt)
  (f : C(F, H))
  (hcoord : ∀ i j x, x ∈ Z.baseSet i → x ∈ Z.baseSet j → ∀ v,
    W.coordChange i j x (f v) = f (Z.coordChange i j x v))

include hbase hindex hcoord in
/-- A fibre map intertwining chart transitions is continuous for the actual glued topologies. -/
theorem continuous_fiberBundleCore_map :
    Continuous (fun p : Z.TotalSpace => (⟨p.proj, f p.2⟩ : W.TotalSpace)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [FiberBundle.continuousAt_totalSpace H]
  refine ⟨Z.continuous_proj.continuousAt, ?_⟩
  have hp : p.proj ∈ Z.baseSet (W.indexAt p.proj) := by
    rw [← hbase]
    exact W.mem_baseSet_at p.proj
  have hchart := ((Z.localTriv (W.indexAt p.proj)).continuousAt
    ((Z.localTriv (W.indexAt p.proj)).mem_source.mpr hp)).snd
  have hf := f.continuous.continuousAt.comp hchart
  apply hf.congr_of_eventuallyEq
  · filter_upwards [Z.continuous_proj.continuousAt
      ((Z.isOpen_baseSet (W.indexAt p.proj)).mem_nhds hp)] with q hq
    change W.coordChange (W.indexAt q.proj) (W.indexAt p.proj) q.proj (f q.2) =
      f (Z.coordChange (Z.indexAt q.proj) (W.indexAt p.proj) q.proj q.2)
    rw [congrFun hindex q.proj]
    exact hcoord _ _ _ (Z.mem_baseSet_at q.proj) hq q.2

/-- The induced continuous bundle map, bundled with its original total-space topologies. -/
@[expose] def fiberBundleCoreMap : C(Z.TotalSpace, W.TotalSpace) :=
  ⟨fun p => ⟨p.proj, f p.2⟩, continuous_fiberBundleCore_map Z W hbase hindex f hcoord⟩

/-- The induced bundle map preserves the actual base point. -/
theorem fiberBundleCoreMap_proj (p : Z.TotalSpace) :
    (fiberBundleCoreMap Z W hbase hindex f hcoord p).proj = p.proj := rfl

/-- The induced bundle map applies exactly the supplied model-fibre map. -/
theorem fiberBundleCoreMap_snd (p : Z.TotalSpace) :
    (fiberBundleCoreMap Z W hbase hindex f hcoord p).2 = f p.2 := rfl

/-- In every original chart the induced map is the specified map of model fibres. -/
theorem fiberBundleCoreMap_localTriv (i : ι) (p : Z.TotalSpace) (hp : p.proj ∈ Z.baseSet i) :
    W.localTriv i (fiberBundleCoreMap Z W hbase hindex f hcoord p) =
      (p.proj, f (Z.localTriv i p).2) := by
  rw [W.localTriv_apply, Z.localTriv_apply]
  change (p.proj, W.coordChange (W.indexAt p.proj) i p.proj (f p.2)) =
    (p.proj, f (Z.coordChange (Z.indexAt p.proj) i p.proj p.2))
  rw [hindex]
  exact congrArg (fun y : H => (p.proj, y))
    (hcoord _ _ _ (Z.mem_baseSet_at p.proj) hp p.2)

/-- Surjectivity of the model map supplies an actual preimage in every target bundle fibre. -/
theorem fiberBundleCoreMap_surjective (hf : Function.Surjective f) :
    Function.Surjective (fiberBundleCoreMap Z W hbase hindex f hcoord) := by
  intro p
  obtain ⟨v, hv⟩ := hf p.2
  refine ⟨⟨p.proj, v⟩, ?_⟩
  exact congrArg (fun w : H => (⟨p.proj, w⟩ : W.TotalSpace)) hv

/-- Each fibre of the induced map is the actual fibre of its model map. -/
@[expose] def fiberBundleCoreMap_fiberEquiv (p : W.TotalSpace) :
    {q : Z.TotalSpace // fiberBundleCoreMap Z W hbase hindex f hcoord q = p} ≃
      {v : F // f v = id (α := H) p.2} where
  toFun q := ⟨q.1.2, congrArg (fun r : W.TotalSpace => id (α := H) r.2) q.2⟩
  invFun v := ⟨⟨p.proj, v.1⟩, congrArg (fun w : H => (⟨p.proj, w⟩ : W.TotalSpace)) v.2⟩
  left_inv q := by
    apply Subtype.ext
    obtain ⟨⟨x, v⟩, h⟩ := q
    have hx := congrArg (fun r : W.TotalSpace => r.proj) h
    change x = p.proj at hx
    cases p
    cases hx
    rfl
  right_inv v := rfl

/-- The fibre equivalence reads exactly the original source fibre value. -/
theorem fiberBundleCoreMap_fiberEquiv_apply (p : W.TotalSpace)
    (q : {q : Z.TotalSpace // fiberBundleCoreMap Z W hbase hindex f hcoord q = p}) :
    (fiberBundleCoreMap_fiberEquiv Z W hbase hindex f hcoord p q).1 =
      id (α := F) q.1.2 := rfl

/-- Its inverse places the model preimage over the original target base point. -/
theorem fiberBundleCoreMap_fiberEquiv_symm_apply (p : W.TotalSpace)
    (v : {v : F // f v = id (α := H) p.2}) :
    ((fiberBundleCoreMap_fiberEquiv Z W hbase hindex f hcoord p).symm v).1 =
      (⟨p.proj, v.1⟩ : Z.TotalSpace) := rfl

/-- The number of sheets over a bundle point is the actual number of model-fibre preimages. -/
theorem fiberBundleCoreMap_card_fiber (p : W.TotalSpace) :
    Nat.card {q : Z.TotalSpace // fiberBundleCoreMap Z W hbase hindex f hcoord q = p} =
      Nat.card (f ⁻¹' {id (α := H) p.2}) :=
  Nat.card_congr (fiberBundleCoreMap_fiberEquiv Z W hbase hindex f hcoord p)

/-- Identity fibre maps induce identity total-space maps. -/
theorem fiberBundleCoreMap_id :
    fiberBundleCoreMap Z Z rfl rfl (ContinuousMap.id F) (by intros; rfl) =
      ContinuousMap.id Z.TotalSpace := rfl

/-- Compatible fibre maps compose as their induced continuous bundle maps do. -/
theorem fiberBundleCoreMap_comp {K : Type*} [TopologicalSpace K]
    (V : FiberBundleCore ι B K) (hbaseV : V.baseSet = W.baseSet)
    (hindexV : V.indexAt = W.indexAt) (g : C(H, K))
    (hg : ∀ i j x, x ∈ W.baseSet i → x ∈ W.baseSet j → ∀ v,
      V.coordChange i j x (g v) = g (W.coordChange i j x v)) :
    fiberBundleCoreMap Z V (hbaseV.trans hbase) (hindexV.trans hindex) (g.comp f)
      (by
        intro i j x hi hj v
        change V.coordChange i j x (g (f v)) = g (f (Z.coordChange i j x v))
        rw [hg i j x (by rwa [hbase]) (by rwa [hbase]), hcoord i j x hi hj v]) =
      (fiberBundleCoreMap W V hbaseV hindexV g hg).comp
        (fiberBundleCoreMap Z W hbase hindex f hcoord) := rfl

/-- A covering of model fibres induces a covering of the original total spaces. -/
theorem fiberBundleCoreMap_isCoveringMap (hf : IsCoveringMap f) :
    IsCoveringMap (fiberBundleCoreMap Z W hbase hindex f hcoord) := by
  let φ := fiberBundleCoreMap Z W hbase hindex f hcoord
  intro y
  let i := W.indexAt y.proj
  let U := Z.baseSet i
  let S := W.proj ⁻¹' U
  have hUW : U ⊆ (W.localTriv i).baseSet := by
    change Z.baseSet i ⊆ W.baseSet i
    rw [hbase]
  let eZ : (φ ⁻¹' S) ≃ₜ U × F :=
    (Z.localTriv i).preimageHomeomorph (s := U) subset_rfl
  let eW : S ≃ₜ U × H := (W.localTriv i).preimageHomeomorph hUW
  have hc := ((isCoveringMap_prodMap_id (A := U) hf).comp_homeomorph eZ).homeomorph_comp eW.symm
  have heq : eW.symm ∘ Prod.map (id : U → U) f ∘ eZ = S.restrictPreimage φ := by
    funext p
    apply eW.injective
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · change f (Z.localTriv i p.1).2 = (W.localTriv i (φ p.1)).2
      exact (congrArg Prod.snd (fiberBundleCoreMap_localTriv Z W hbase hindex f hcoord i
        p.1 p.2)).symm
  rw [heq] at hc
  have hS : IsOpen S := (Z.isOpen_baseSet i).preimage W.continuous_proj
  have hpre : IsOpen (φ ⁻¹' S) := hS.preimage φ.continuous
  apply IsCoveringMapOn.of_isCoveringMap_restrictPreimage S hS hpre hc y
  change y.proj ∈ Z.baseSet (W.indexAt y.proj)
  rw [← hbase]
  exact W.mem_baseSet_at y.proj

end Smoothability
