/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-! # Bundles associated to continuous group cocycles

A continuous group cocycle gives Mathlib's standard fibre-bundle core by left translations.
The fibres carry their usual right group action, which commutes with every chart transition.
-/

public section
noncomputable section
open Bundle Set
open scoped Topology

namespace Smoothability
variable {ι B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- A continuous group cocycle determines a locally trivial bundle with group fibre. -/
@[expose] def groupCocycleFiberBundleCore (U : ι → Set B) (hU : ∀ i, IsOpen (U i))
    (indexAt : B → ι) (hcover : ∀ x, x ∈ U (indexAt x)) (g : ι → ι → B → G)
    (hcont : ∀ i j, ContinuousOn (g i j) (U i ∩ U j))
    (hself : ∀ i x, x ∈ U i → g i i x = 1)
    (hmul : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g j k x * g i j x = g i k x) :
    FiberBundleCore ι B G where
  baseSet := U
  isOpen_baseSet := hU
  indexAt := indexAt
  mem_baseSet_at := hcover
  coordChange i j x v := g i j x * v
  coordChange_self i x hx v := by rw [hself i x hx, one_mul]
  continuousOn_coordChange i j := by
    exact ((hcont i j).comp continuous_fst.continuousOn
      (fun (p : B × G) (hp : p ∈ (U i ∩ U j) ×ˢ (univ : Set G)) => hp.1)).mul
      continuous_snd.continuousOn
  coordChange_comp i j k x hx v := by
    rw [← mul_assoc, hmul i j k x hx.1.1 hx.1.2 hx.2]

variable (U : ι → Set B) (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι)
  (hcover : ∀ x, x ∈ U (indexAt x)) (g : ι → ι → B → G)
  (hcont : ∀ i j, ContinuousOn (g i j) (U i ∩ U j))
  (hself : ∀ i x, x ∈ U i → g i i x = 1)
  (hmul : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g j k x * g i j x = g i k x)

local notation "Z" => groupCocycleFiberBundleCore U hU indexAt hcover g hcont hself hmul

/-- The constructed bundle has exactly the supplied group-valued transition functions. -/
theorem groupCocycleFiberBundleCore_coordChange (i j : ι) (x : B) (v : G) :
    (Z).coordChange i j x v = g i j x * v := rfl

/-- Its standard local chart uses the original cocycle from the chosen fibre chart. -/
theorem groupCocycleFiberBundleCore_localTriv (i : ι) (p : (Z).TotalSpace) :
    (Z).localTriv i p = (p.proj, g (indexAt p.proj) i p.proj * (id (α := G) p.2)) := rfl

/-- Right multiplication in a fibre commutes with every bundle-coordinate transition. -/
theorem groupCocycleFiberBundleCore_coordChange_mul (i j : ι) (x : B) (v k : G) :
    (Z).coordChange i j x (v * k) = (Z).coordChange i j x v * k := (mul_assoc _ _ _).symm

/-- The fibrewise right group action is jointly continuous in the actual bundle topology. -/
theorem groupCocycleFiberBundleCore_continuous_rightMul :
    Continuous (fun p : (Z).TotalSpace × G =>
      (⟨p.1.proj, (id (α := G) p.1.2) * p.2⟩ : (Z).TotalSpace)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [FiberBundle.continuousAt_totalSpace G]
  have hb : Continuous (fun q : (Z).TotalSpace × G => q.1.proj) :=
    (FiberBundle.continuous_proj G (Z).Fiber).comp continuous_fst
  refine ⟨hb.continuousAt, ?_⟩
  have hchart := (((Z).localTrivAt p.1.proj).continuousAt
    (by exact FiberBundleCore.mk_mem_localTrivAt_source Z p.1.proj p.1.2)).comp
      continuous_fst.continuousAt
  have hm := hchart.snd.mul continuous_snd.continuousAt
  convert hm using 1
  ext q
  simp only [FiberBundleCore.localTrivAt]
  exact (mul_assoc _ _ _).symm

/-- Right translation by a fixed group element is a homeomorphism over the same base. -/
@[expose] def groupCocycleFiberBundleCore_rightMulHomeomorph (k : G) :
    (Z).TotalSpace ≃ₜ (Z).TotalSpace where
  toFun p := ⟨p.proj, (id (α := G) p.2) * k⟩
  invFun p := ⟨p.proj, (id (α := G) p.2) * k⁻¹⟩
  left_inv p := by
    change (⟨p.proj, ((id (α := G) p.2) * k) * k⁻¹⟩ : (Z).TotalSpace) = p
    rw [mul_inv_cancel_right]
    rfl
  right_inv p := by
    change (⟨p.proj, ((id (α := G) p.2) * k⁻¹) * k⟩ : (Z).TotalSpace) = p
    rw [inv_mul_cancel_right]
    rfl
  continuous_toFun :=
    (groupCocycleFiberBundleCore_continuous_rightMul U hU indexAt hcover g hcont hself hmul).comp
      (continuous_id.prodMk continuous_const)
  continuous_invFun :=
    (groupCocycleFiberBundleCore_continuous_rightMul U hU indexAt hcover g hcont hself hmul).comp
      (continuous_id.prodMk continuous_const)

/-- Right translation preserves the bundle's actual base point. -/
theorem groupCocycleFiberBundleCore_rightMulHomeomorph_proj (k : G) (p : (Z).TotalSpace) :
    (groupCocycleFiberBundleCore_rightMulHomeomorph U hU indexAt hcover g hcont hself hmul
      k p).proj =
      p.proj := rfl

/-- Right translation has the prescribed value in the actual fibre. -/
theorem groupCocycleFiberBundleCore_rightMulHomeomorph_snd (k : G) (p : (Z).TotalSpace) :
    (groupCocycleFiberBundleCore_rightMulHomeomorph U hU indexAt hcover g hcont hself hmul k p).2 =
      (id (α := G) p.2) * k := rfl

/-- The identity of the structure group fixes every bundle point. -/
theorem groupCocycleFiberBundleCore_rightMulHomeomorph_one (p : (Z).TotalSpace) :
    groupCocycleFiberBundleCore_rightMulHomeomorph U hU indexAt hcover g hcont hself hmul 1 p = p :=
  congrArg (fun k : G => (⟨p.proj, k⟩ : (Z).TotalSpace)) (mul_one (id (α := G) p.2))

/-- Successive right translations multiply in the original structure group. -/
theorem groupCocycleFiberBundleCore_rightMulHomeomorph_mul (k l : G) (p : (Z).TotalSpace) :
    groupCocycleFiberBundleCore_rightMulHomeomorph U hU indexAt hcover g hcont hself hmul l
      (groupCocycleFiberBundleCore_rightMulHomeomorph U hU indexAt hcover g hcont hself hmul k p) =
        groupCocycleFiberBundleCore_rightMulHomeomorph U hU indexAt hcover g hcont hself hmul
          (k * l) p :=
  congrArg (fun k : G => (⟨p.proj, k⟩ : (Z).TotalSpace)) (mul_assoc (id (α := G) p.2) k l)

/-- The canonical right action on a cocycle bundle is free. -/
theorem groupCocycleFiberBundleCore_rightMulHomeomorph_free (p : (Z).TotalSpace) (k l : G)
    (h : groupCocycleFiberBundleCore_rightMulHomeomorph U hU indexAt hcover g hcont hself hmul k p =
      groupCocycleFiberBundleCore_rightMulHomeomorph U hU indexAt hcover g hcont hself hmul l p) :
    k = l := by
  have he := congrArg (fun q : (Z).TotalSpace => id (α := G) q.2) h
  change (id (α := G) p.2) * k = (id (α := G) p.2) * l at he
  exact mul_left_cancel he

/-- Every pair of points in one actual bundle fibre differs by a unique structure-group element. -/
theorem groupCocycleFiberBundleCore_rightMulHomeomorph_existsUnique (p q : (Z).TotalSpace)
    (h : p.proj = q.proj) :
    ∃! k : G, groupCocycleFiberBundleCore_rightMulHomeomorph U hU indexAt hcover g
      hcont hself hmul k p = q := by
  have he : groupCocycleFiberBundleCore_rightMulHomeomorph U hU indexAt hcover g hcont hself hmul
      ((id (α := G) p.2)⁻¹ * (id (α := G) q.2)) p = q := by
    change (⟨p.proj, (id (α := G) p.2) * ((id (α := G) p.2)⁻¹ * (id (α := G) q.2))⟩ :
      (Z).TotalSpace) = q
    rw [mul_inv_cancel_left]
    cases p
    cases q
    cases h
    rfl
  refine ⟨(id (α := G) p.2)⁻¹ * (id (α := G) q.2), he, ?_⟩
  intro k hk
  exact groupCocycleFiberBundleCore_rightMulHomeomorph_free U hU indexAt hcover g
    hcont hself hmul p _ _ (hk.trans he.symm)

end Smoothability
