/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechCocycleBundle
public import Smoothability.Topology.FiberBundleCoreMap

/-! # Maps of the actual bundles of compatible Čech cocycles -/

public section
noncomputable section
open Bundle TopologicalSpace

namespace Smoothability
variable {X ι E G : Type*} [TopologicalSpace X]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ)
  (l : CechContinuousCochain (fun i => (U i : Set X)) E 1)
  (hl : IsCechOneCocycle (fun i => (U i : Set X)) l)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (φ : E →ₜ* G)
  (hφ : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a), φ (l a x) = g a x)

local notation "L" => cechCocycleBundleCore U l hl hU
local notation "Z" => cechCocycleBundleCore U g hg hU

include hφ in
/-- Compatibility of the original cocycles intertwines the actual bundle coordinates. -/
theorem cechCocycleBundleMap_coord (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (v : E) :
    (Z).coordChange i j x (φ v) = φ ((L).coordChange i j x v) := by
  rw [cechCocycleBundleCore_coordChange U g hg hU i j x hi hj,
    cechCocycleBundleCore_coordChange U l hl hU i j x hi hj, map_mul]
  exact congrArg (fun t : G => t * φ v) (hφ ![i, j] _).symm

/-- The actual continuous map over the original base induced by the group homomorphism. -/
@[expose] def cechCocycleBundleMap : C((L).TotalSpace, (Z).TotalSpace) :=
  fiberBundleCoreMap L Z rfl rfl φ.toContinuousMap
    (cechCocycleBundleMap_coord U hU l hl g hg φ hφ)

/-- The induced map preserves the actual base point. -/
theorem cechCocycleBundleMap_proj (p : (L).TotalSpace) :
    (cechCocycleBundleMap U hU l hl g hg φ hφ p).proj = p.proj := rfl

/-- Its fibre value is precisely the original group homomorphism. -/
theorem cechCocycleBundleMap_snd (p : (L).TotalSpace) :
    (cechCocycleBundleMap U hU l hl g hg φ hφ p).2 = φ p.2 := rfl

/-- In each chart the bundle map is the specified map of the original model fibres. -/
theorem cechCocycleBundleMap_localTriv (i : ι) (p : (L).TotalSpace) (hp : p.proj ∈ U i) :
    (Z).localTriv i (cechCocycleBundleMap U hU l hl g hg φ hφ p) =
      (p.proj, φ ((L).localTriv i p).2) :=
  fiberBundleCoreMap_localTriv _ _ _ _ _ _ i p hp

/-- A surjective original group map produces a surjective map of actual total spaces. -/
theorem cechCocycleBundleMap_surjective (hs : Function.Surjective φ) :
    Function.Surjective (cechCocycleBundleMap U hU l hl g hg φ hφ) :=
  fiberBundleCoreMap_surjective _ _ _ _ _ _ hs

/-- A covering of the original groups gives a covering of these actual glued total spaces. -/
theorem cechCocycleBundleMap_isCoveringMap (hc : IsCoveringMap φ) :
    IsCoveringMap (cechCocycleBundleMap U hU l hl g hg φ hφ) :=
  fiberBundleCoreMap_isCoveringMap _ _ _ _ _ _ hc

/-- Each fibre has exactly the cardinality of the original group-map fibre. -/
theorem cechCocycleBundleMap_card_fiber (p : (Z).TotalSpace) :
    Nat.card {q : (L).TotalSpace // cechCocycleBundleMap U hU l hl g hg φ hφ q = p} =
      Nat.card (φ ⁻¹' {id (α := G) p.2}) :=
  fiberBundleCoreMap_card_fiber _ _ _ _ _ _ p

end Smoothability
