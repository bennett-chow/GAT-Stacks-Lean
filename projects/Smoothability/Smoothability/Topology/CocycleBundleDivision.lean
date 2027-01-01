/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechCocycleBundleAction

/-!
# Continuous division in actual cocycle principal bundles

The domain of division is the actual equal-base fibre product, with its subtype topology.
The stored group-coordinate formula is continuous there because every common chart change
multiplies both coordinates on the left by the same factor.
-/

public section
noncomputable section
open Bundle Set TopologicalSpace
open scoped Topology

namespace Smoothability

section GroupCocycle

variable {ι B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]
  (U : ι → Set B) (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι)
  (hcover : ∀ x, x ∈ U (indexAt x)) (g : ι → ι → B → G)
  (hcont : ∀ i j, ContinuousOn (g i j) (U i ∩ U j))
  (hself : ∀ i x, x ∈ U i → g i i x = 1)
  (hmul : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    g j k x * g i j x = g i k x)

local notation "Z" => groupCocycleFiberBundleCore U hU indexAt hcover g hcont hself hmul
local notation "Pairs" =>
  {pq : FiberBundleCore.TotalSpace Z × FiberBundleCore.TotalSpace Z //
    Bundle.TotalSpace.proj (Prod.fst pq) = Bundle.TotalSpace.proj (Prod.snd pq)}
local notation "ρ" =>
  groupCocycleFiberBundleCore_rightMulHomeomorph U hU indexAt hcover g hcont hself hmul

/-- The right-division coordinate is unchanged by a common local chart change. -/
theorem groupCocycleFiberBundleCore_division_eq_localTriv (i : ι) (p : Pairs) :
    (id (α := G) p.1.1.2)⁻¹ * (id (α := G) p.1.2.2) =
      ((Z).localTriv i p.1.1).2⁻¹ * ((Z).localTriv i p.1.2).2 := by
  change (id (α := G) p.1.1.2)⁻¹ * (id (α := G) p.1.2.2) =
    (g (indexAt p.1.1.proj) i p.1.1.proj * (id (α := G) p.1.1.2))⁻¹ *
      (g (indexAt p.1.2.proj) i p.1.2.proj * (id (α := G) p.1.2.2))
  rw [← p.2]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Continuous right division on the actual equal-base fibre product. Its value is the
unique group element taking the first point to the second by the principal right action. -/
@[expose] def groupCocycleFiberBundleCore_division : C(Pairs, G) where
  toFun p := (id (α := G) p.1.1.2)⁻¹ * (id (α := G) p.1.2.2)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro p
    let e := (Z).localTrivAt p.1.1.proj
    have hp : p.1.1 ∈ e.source :=
      FiberBundleCore.mk_mem_localTrivAt_source Z p.1.1.proj p.1.1.2
    have hq : p.1.2 ∈ e.source := by
      change p.1.2.proj ∈ U (indexAt p.1.1.proj)
      rw [← p.2]
      exact hcover _
    have hc₁ : ContinuousAt (fun q : Pairs => e q.1.1) p := (e.continuousAt hp).comp
      (f := fun q : Pairs => q.val.1)
      (continuous_fst.comp continuous_subtype_val).continuousAt
    have hc₂ : ContinuousAt (fun q : Pairs => e q.1.2) p := (e.continuousAt hq).comp
      (f := fun q : Pairs => q.val.2)
      (continuous_snd.comp continuous_subtype_val).continuousAt
    have hc := hc₁.snd.inv.mul hc₂.snd
    convert hc using 1
    ext q
    exact groupCocycleFiberBundleCore_division_eq_localTriv U hU indexAt hcover g
      hcont hself hmul (indexAt p.1.1.proj) q

local notation "δ" =>
  groupCocycleFiberBundleCore_division U hU indexAt hcover g hcont hself hmul

/-- Division has the original right action as its defining equation. -/
theorem groupCocycleFiberBundleCore_rightMul_division (p : Pairs) :
    ρ (δ p) p.1.1 = p.1.2 := by
  change (⟨p.1.1.proj,
    (id (α := G) p.1.1.2) *
      ((id (α := G) p.1.1.2)⁻¹ * (id (α := G) p.1.2.2))⟩ : (Z).TotalSpace) = p.1.2
  rw [mul_inv_cancel_left]
  rcases p with ⟨⟨⟨x, v⟩, ⟨y, w⟩⟩, h⟩
  cases h
  rfl

/-- Continuous families of equal-base points have a continuous division function. -/
@[expose] def groupCocycleFiberBundleCore_divisionOfMaps
    {A : Type*} [TopologicalSpace A] (p q : C(A, (Z).TotalSpace))
    (h : ∀ a, (p a).proj = (q a).proj) : C(A, G) :=
  (δ).comp ⟨fun a => ⟨(p a, q a), h a⟩, by fun_prop⟩

/-- A lift of a base map trivializes its actual topological pullback principal bundle.
This form consumes the disk-lift theorem directly without changing its cocycle or base. -/
@[expose] def groupCocycleFiberBundleCore_pullbackSectionHomeomorph
    {A : Type*} [TopologicalSpace A] (f : C(A, B)) (s : C(A, (Z).TotalSpace))
    (hs : ∀ a, (s a).proj = f a) :
    A × G ≃ₜ {p : A × (Z).TotalSpace // f p.1 = p.2.proj} := by
  let P := {p : A × (Z).TotalSpace // f p.1 = p.2.proj}
  let a : C(P, A) := ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩
  let q : C(P, (Z).TotalSpace) :=
    ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩
  let d := groupCocycleFiberBundleCore_divisionOfMaps U hU indexAt hcover g hcont hself hmul
    (s.comp a) q (fun p => (hs p.1.1).trans p.2)
  exact
    { toFun := fun p => ⟨(p.1, ρ p.2 (s p.1)), (hs p.1).symm⟩
      invFun := fun p => (p.1.1, d p)
      left_inv := by
        intro p
        apply Prod.ext
        · rfl
        · change (id (α := G) (s p.1).2)⁻¹ *
            ((id (α := G) (s p.1).2) * p.2) = p.2
          exact inv_mul_cancel_left _ _
      right_inv := by
        intro p
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact groupCocycleFiberBundleCore_rightMul_division U hU indexAt hcover g
            hcont hself hmul ⟨(s p.1.1, p.1.2), (hs p.1.1).trans p.2⟩
      continuous_toFun :=
        (continuous_fst.prodMk
          ((groupCocycleFiberBundleCore_continuous_rightMul U hU indexAt hcover g
            hcont hself hmul).comp
              ((s.continuous.comp continuous_fst).prodMk continuous_snd))).subtype_mk _
      continuous_invFun := a.continuous.prodMk d.continuous }

/-- The pullback trivialization preserves its original base coordinate. -/
theorem groupCocycleFiberBundleCore_pullbackSectionHomeomorph_proj
    {A : Type*} [TopologicalSpace A] (f : C(A, B)) (s : C(A, (Z).TotalSpace))
    (hs : ∀ a, (s a).proj = f a) (p : A × G) :
    (groupCocycleFiberBundleCore_pullbackSectionHomeomorph U hU indexAt hcover g
      hcont hself hmul f s hs p).1.1 = p.1 := rfl

/-- The pullback trivialization uses the original principal action. -/
theorem groupCocycleFiberBundleCore_pullbackSectionHomeomorph_equivariant
    {A : Type*} [TopologicalSpace A] (f : C(A, B)) (s : C(A, (Z).TotalSpace))
    (hs : ∀ a, (s a).proj = f a) (x : A) (a k : G) :
    (groupCocycleFiberBundleCore_pullbackSectionHomeomorph U hU indexAt hcover g
      hcont hself hmul f s hs (x, a * k)).1.2 =
        ρ k ((groupCocycleFiberBundleCore_pullbackSectionHomeomorph U hU indexAt hcover g
          hcont hself hmul f s hs (x, a)).1.2) :=
  (groupCocycleFiberBundleCore_rightMulHomeomorph_mul U hU indexAt hcover g hcont
    hself hmul a k (s x)).symm

end GroupCocycle

section CechCocycle

variable {X ι G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)

local notation "Z" => cechCocycleBundleCore U g hg hU

/-- Continuous right division for the original continuous Čech cocycle. -/
@[expose] def cechCocycleBundleDivision :
    C({pq : FiberBundleCore.TotalSpace Z × FiberBundleCore.TotalSpace Z //
    Bundle.TotalSpace.proj (Prod.fst pq) = Bundle.TotalSpace.proj (Prod.snd pq)}, G) :=
  groupCocycleFiberBundleCore_division (fun i => (U i : Set X)) _
    (cechCoverIndex U hU) (cechCoverIndex_mem U hU) (cechExtendedTransition U g)
    (cechExtendedTransition_continuousOn U g) (cechExtendedTransition_self U g hg)
    (cechExtendedTransition_mul U g hg)

/-- The natural adapter for two continuous maps to the original Čech bundle. -/
@[expose] def cechCocycleBundleDivisionOfMaps
    {A : Type*} [TopologicalSpace A] (p q : C(A, (Z).TotalSpace))
    (h : ∀ a, (p a).proj = (q a).proj) : C(A, G) :=
  (cechCocycleBundleDivision U hU g hg).comp
    ⟨fun a => ⟨(p a, q a), h a⟩, by fun_prop⟩

/-- The actual principal action takes the first family to the second by their division. -/
theorem cechCocycleBundleRightTranslation_divisionOfMaps
    {A : Type*} [TopologicalSpace A] (p q : C(A, (Z).TotalSpace))
    (h : ∀ a, (p a).proj = (q a).proj) (a : A) :
    cechCocycleBundleRightTranslation U hU g hg
      (cechCocycleBundleDivisionOfMaps U hU g hg p q h a) (p a) = q a :=
  groupCocycleFiberBundleCore_rightMul_division (fun i => (U i : Set X)) _
    (cechCoverIndex U hU) (cechCoverIndex_mem U hU) (cechExtendedTransition U g)
    (cechExtendedTransition_continuousOn U g) (cechExtendedTransition_self U g hg)
    (cechExtendedTransition_mul U g hg) ⟨(p a, q a), h a⟩

/-- A continuous lift trivializes the actual pullback of the original Čech bundle. -/
@[expose] def cechCocycleBundlePullbackSectionHomeomorph
    {A : Type*} [TopologicalSpace A] (f : C(A, X)) (s : C(A, (Z).TotalSpace))
    (hs : ∀ a, (s a).proj = f a) :
    A × G ≃ₜ {p : A × (Z).TotalSpace // f p.1 = p.2.proj} :=
  groupCocycleFiberBundleCore_pullbackSectionHomeomorph (fun i => (U i : Set X)) _
    (cechCoverIndex U hU) (cechCoverIndex_mem U hU) (cechExtendedTransition U g)
    (cechExtendedTransition_continuousOn U g) (cechExtendedTransition_self U g hg)
    (cechExtendedTransition_mul U g hg) f s hs

end CechCocycle

end Smoothability
