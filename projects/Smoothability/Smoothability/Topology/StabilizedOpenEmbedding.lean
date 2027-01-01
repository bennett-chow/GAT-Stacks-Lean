/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Data.Set.UnionLift
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Maps.Basic

/-! # Original limits of locally stabilized open embeddings

The map is the existing `Set.liftCover` of the actual stage restrictions.
All-tail equality on U_n gives agreement on every overlap by comparing two
indices with their maximum. Consequently monotonicity of the U_n is not
needed: they need only be an open cover for the topological conclusions.

Injectivity comes from a common later injective stage. Images of open sets
are unions of their original stage images, giving openness directly. No
invariance of domain, limit-map continuity, or limit-map injectivity is a
hypothesis. The parameter version uses the original product topology and
the uniform sets P × U_n, with no restriction on the parameter topology.
-/

public section
noncomputable section

open Set Topology

namespace Smoothability.StabilizedOpenEmbedding

section Maps

variable {X Y : Type*}

/-- Comparing through a common later stage proves actual overlap agreement. -/
theorem overlap_eq (f : ℕ → X → Y) (U : ℕ → Set X)
    (hcoh : ∀ n m, n ≤ m → Set.EqOn (f m) (f n) (U n))
    (n m : ℕ) (x : X) (hn : x ∈ U n) (hm : x ∈ U m) : f n x = f m x :=
  (hcoh n (max n m) (le_max_left n m) hn).symm.trans
    (hcoh m (max n m) (le_max_right n m) hm)

/-- The stabilized map glues the original stage restrictions on the actual cover. -/
@[expose] def map (f : ℕ → X → Y) (U : ℕ → Set X)
    (hcoh : ∀ n m, n ≤ m → Set.EqOn (f m) (f n) (U n))
    (hcover : ⋃ n, U n = univ) : X → Y :=
  Set.liftCover U (fun n x => f n x.val) (overlap_eq f U hcoh) hcover

/-- The constructed map agrees with each original stage on that stage's set. -/
theorem map_eqOn (f : ℕ → X → Y) (U : ℕ → Set X)
    (hcoh : ∀ n m, n ≤ m → Set.EqOn (f m) (f n) (U n))
    (hcover : ⋃ n, U n = univ) (n : ℕ) :
    Set.EqOn (map f U hcoh hcover) (f n) (U n) := by
  intro x hx
  exact Set.liftCover_of_mem hx

/-- Equality on any additional set that is fixed by every later stage also
passes to the same map. This retains closed-set identities when the cover
used for continuity consists of open sets. -/
theorem map_eqOn_of_tail (f : ℕ → X → Y) (U : ℕ → Set X)
    (hcoh : ∀ n m, n ≤ m → Set.EqOn (f m) (f n) (U n))
    (hcover : ⋃ n, U n = univ) (n : ℕ) (V : Set X)
    (hV : ∀ m, n ≤ m → Set.EqOn (f m) (f n) V) :
    Set.EqOn (map f U hcoh hcover) (f n) V := by
  intro x hx
  obtain ⟨k, hk⟩ := Set.iUnion_eq_univ_iff.mp hcover x
  calc
    map f U hcoh hcover x = f k x := map_eqOn f U hcoh hcover k hk
    _ = f (max n k) x := (hcoh k (max n k) (le_max_right n k) hk).symm
    _ = f n x := hV (max n k) (le_max_left n k) hx

/-- Two arbitrary original points can be compared in a common later
injective stage, without requiring the covering sets to be monotone. -/
theorem map_injective (f : ℕ → X → Y) (U : ℕ → Set X)
    (hcoh : ∀ n m, n ≤ m → Set.EqOn (f m) (f n) (U n))
    (hcover : ⋃ n, U n = univ) (hf : ∀ n, Function.Injective (f n)) :
    Function.Injective (map f U hcoh hcover) := by
  intro x y hxy
  obtain ⟨n, hn⟩ := Set.iUnion_eq_univ_iff.mp hcover x
  obtain ⟨m, hm⟩ := Set.iUnion_eq_univ_iff.mp hcover y
  apply hf (max n m)
  calc
    f (max n m) x = f n x := hcoh n (max n m) (le_max_left n m) hn
    _ = map f U hcoh hcover x := (map_eqOn f U hcoh hcover n hn).symm
    _ = map f U hcoh hcover y := hxy
    _ = f m y := map_eqOn f U hcoh hcover m hm
    _ = f (max n m) y := (hcoh m (max n m) (le_max_right n m) hm).symm

/-- The exact image is a union of original stage images of actual cover pieces. -/
theorem map_image (f : ℕ → X → Y) (U : ℕ → Set X)
    (hcoh : ∀ n m, n ≤ m → Set.EqOn (f m) (f n) (U n))
    (hcover : ⋃ n, U n = univ) (V : Set X) :
    map f U hcoh hcover '' V = ⋃ n, f n '' (V ∩ U n) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := Set.iUnion_eq_univ_iff.mp hcover x
    exact mem_iUnion.mpr ⟨n, x, ⟨hx, hn⟩, (map_eqOn f U hcoh hcover n hn).symm⟩
  · intro hy
    obtain ⟨n, x, hx, hfx⟩ := mem_iUnion.mp hy
    exact ⟨x, hx.1, (map_eqOn f U hcoh hcover n hx.2).trans hfx⟩

end Maps

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Local continuity of the original stages suffices on the original open cover. -/
theorem continuous_map (f : ℕ → X → Y) (U : ℕ → Set X)
    (hcoh : ∀ n m, n ≤ m → Set.EqOn (f m) (f n) (U n))
    (hcover : ⋃ n, U n = univ) (hU : ∀ n, IsOpen (U n))
    (hf : ∀ n, ContinuousOn (f n) (U n)) : Continuous (map f U hcoh hcover) :=
  continuous_of_continuousOn_iUnion_of_isOpen
    (fun n => (hf n).congr (map_eqOn f U hcoh hcover n)) hU hcover

/-- Openness follows by taking the union of the actual open stage images. -/
theorem isOpenMap_map (f : ℕ → X → Y) (U : ℕ → Set X)
    (hcoh : ∀ n m, n ≤ m → Set.EqOn (f m) (f n) (U n))
    (hcover : ⋃ n, U n = univ) (hU : ∀ n, IsOpen (U n))
    (hf : ∀ n, IsOpenMap (f n)) : IsOpenMap (map f U hcoh hcover) := by
  intro V hV
  rw [map_image]
  exact isOpen_iUnion fun n => hf n _ (hV.inter (hU n))

/-- The original locally stabilized map is an open embedding. All three
ingredients are proved directly from the original stages and open cover. -/
theorem isOpenEmbedding_map (f : ℕ → X → Y) (U : ℕ → Set X)
    (hcoh : ∀ n m, n ≤ m → Set.EqOn (f m) (f n) (U n))
    (hcover : ⋃ n, U n = univ) (hU : ∀ n, IsOpen (U n))
    (hf : ∀ n, IsOpenEmbedding (f n)) : IsOpenEmbedding (map f U hcoh hcover) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_map f U hcoh hcover hU (fun n => (hf n).continuous.continuousOn))
    (map_injective f U hcoh hcover (fun n => (hf n).injective))
    (isOpenMap_map f U hcoh hcover hU (fun n => (hf n).isOpenMap))

end Topology

section Parameters

variable {P X Y : Type*}

/-- The original cover induces the actual uniform cover on the product. -/
theorem preimage_snd_cover (U : ℕ → Set X) (hcover : ⋃ n, U n = univ) :
    (⋃ n, (Prod.snd : P × X → X) ⁻¹' U n) = univ := by
  rw [← preimage_iUnion, hcover, preimage_univ]

/-- The joint limit glues the original functions on P × U_n. The parameter
space is not altered and no pointwise-to-uniform continuity principle is used. -/
@[expose] def jointMap (f : ℕ → P × X → Y) (U : ℕ → Set X)
    (hcoh : ∀ n m, n ≤ m → Set.EqOn (f m) (f n) (Prod.snd ⁻¹' U n))
    (hcover : ⋃ n, U n = univ) : P × X → Y :=
  map f (fun n => Prod.snd ⁻¹' U n) hcoh (preimage_snd_cover U hcover)

/-- The joint map retains the exact stage equation at every original parameter. -/
theorem jointMap_eqOn (f : ℕ → P × X → Y) (U : ℕ → Set X)
    (hcoh : ∀ n m, n ≤ m → Set.EqOn (f m) (f n) (Prod.snd ⁻¹' U n))
    (hcover : ⋃ n, U n = univ) (n : ℕ) :
    Set.EqOn (jointMap f U hcoh hcover) (f n) (Prod.snd ⁻¹' U n) :=
  map_eqOn f (fun n => Prod.snd ⁻¹' U n) hcoh (preimage_snd_cover U hcover) n

/-- Each fibre is exactly the same stabilized map constructed on the original
space X, not a separately chosen or re-topologized limit. -/
theorem jointMap_fiber_eq (f : ℕ → P × X → Y) (U : ℕ → Set X)
    (hcoh : ∀ n m, n ≤ m → Set.EqOn (f m) (f n) (Prod.snd ⁻¹' U n))
    (hcover : ⋃ n, U n = univ) (p : P) :
    (fun x => jointMap f U hcoh hcover (p, x)) =
      map (fun n x => f n (p, x)) U
        (fun n m hnm x hx => hcoh n m hnm (show (p, x) ∈ Prod.snd ⁻¹' U n from hx))
        hcover := by
  funext x
  obtain ⟨n, hn⟩ := Set.iUnion_eq_univ_iff.mp hcover x
  calc
    jointMap f U hcoh hcover (p, x) = f n (p, x) :=
      jointMap_eqOn f U hcoh hcover n hn
    _ = map (fun n x => f n (p, x)) U
        (fun n m hnm x hx => hcoh n m hnm (show (p, x) ∈ Prod.snd ⁻¹' U n from hx))
        hcover x :=
      (map_eqOn (fun n x => f n (p, x)) U
        (fun n m hnm x hx => hcoh n m hnm (show (p, x) ∈ Prod.snd ⁻¹' U n from hx))
        hcover n hn).symm

variable [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

/-- Actual joint continuity follows from uniform local stabilization on
P × U_n and joint continuity of the original stages. -/
theorem continuous_jointMap (f : ℕ → P × X → Y) (U : ℕ → Set X)
    (hcoh : ∀ n m, n ≤ m → Set.EqOn (f m) (f n) (Prod.snd ⁻¹' U n))
    (hcover : ⋃ n, U n = univ) (hU : ∀ n, IsOpen (U n))
    (hf : ∀ n, Continuous (f n)) : Continuous (jointMap f U hcoh hcover) :=
  continuous_map f (fun n => Prod.snd ⁻¹' U n) hcoh (preimage_snd_cover U hcover)
    (fun n => (hU n).preimage continuous_snd) (fun n => (hf n).continuousOn)

omit [TopologicalSpace P] in
/-- Every original fibre of the joint limit remains an open embedding.
Joint continuity is supplied separately by `continuous_jointMap`. -/
theorem isOpenEmbedding_jointMap_fiber (f : ℕ → P × X → Y) (U : ℕ → Set X)
    (hcoh : ∀ n m, n ≤ m → Set.EqOn (f m) (f n) (Prod.snd ⁻¹' U n))
    (hcover : ⋃ n, U n = univ) (hU : ∀ n, IsOpen (U n))
    (hf : ∀ n p, IsOpenEmbedding fun x => f n (p, x)) (p : P) :
    IsOpenEmbedding fun x => jointMap f U hcoh hcover (p, x) := by
  rw [jointMap_fiber_eq]
  exact isOpenEmbedding_map _ U _ hcover hU (fun n => hf n p)

end Parameters

end Smoothability.StabilizedOpenEmbedding
