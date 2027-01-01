/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.CocycleSectionComparison
public import Smoothability.Topology.ClosedBaseCoverHomeomorph
/-! # Gluing original principal bundles from matching section transitions. -/
public section
noncomputable section
open Bundle Set TopologicalSpace
namespace Smoothability

/-- Pointwise division in the original cocycle bundle recovers its second point. -/
theorem cechCocycleBundleRightTranslation_division
    {X ι G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = univ)
    (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
    (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
    (p : {pq : (cechCocycleBundleCore U g hg hU).TotalSpace ×
      (cechCocycleBundleCore U g hg hU).TotalSpace // pq.1.proj = pq.2.proj}) :
    cechCocycleBundleRightTranslation U hU g hg
      (cechCocycleBundleDivision U hU g hg p) p.val.1 = p.val.2 :=
  groupCocycleFiberBundleCore_rightMul_division (fun i => (U i : Set X)) _
    (cechCoverIndex U hU) (cechCoverIndex_mem U hU) (cechExtendedTransition U g)
    (cechExtendedTransition_continuousOn U g) (cechExtendedTransition_self U g hg)
    (cechExtendedTransition_mul U g hg) p

variable {X ι κ G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]
  (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = univ)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (V : κ → Opens X) (hV : ⋃ i, (V i : Set X) = univ)
  (h : CechContinuousCochain (fun i => (V i : Set X)) G 1)
  (hh : IsCechOneCocycle (fun i => (V i : Set X)) h)
  (A B : Set X)
  (sA : C(A, (cechCocycleBundleCore U g hg hU).TotalSpace))
  (sB : C(B, (cechCocycleBundleCore U g hg hU).TotalSpace))
  (tA : C(A, (cechCocycleBundleCore V h hh hV).TotalSpace))
  (tB : C(B, (cechCocycleBundleCore V h hh hV).TotalSpace))
  (hsA : ∀ x, (sA x).proj = x.val) (hsB : ∀ x, (sB x).proj = x.val)
  (htA : ∀ x, (tA x).proj = x.val) (htB : ∀ x, (tB x).proj = x.val)

local notation "P" => cechCocycleBundleCore U g hg hU
local notation "Q" => cechCocycleBundleCore V h hh hV
local notation "δ₁" => cechCocycleBundleDivision U hU g hg
local notation "δ₂" => cechCocycleBundleDivision V hV h hh
local notation "ρ₂" => cechCocycleBundleRightTranslation V hV h hh
local notation "eA" => cechCocycleBundleSectionComparison U hU g hg V hV h hh A sA tA hsA htA
local notation "eB" => cechCocycleBundleSectionComparison U hU g hg V hV h hh B sB tB hsB htB

variable (hseam : ∀ (x : X) (hxA : x ∈ A) (hxB : x ∈ B),
      cechCocycleBundleDivision U hU g hg
        ⟨(sB ⟨x, hxB⟩, sA ⟨x, hxA⟩), (hsB ⟨x, hxB⟩).trans (hsA ⟨x, hxA⟩).symm⟩ =
        cechCocycleBundleDivision V hV h hh
          ⟨(tB ⟨x, hxB⟩, tA ⟨x, hxA⟩), (htB ⟨x, hxB⟩).trans (htA ⟨x, hxA⟩).symm⟩)

include hseam in
/-- Equal original overlap division functions make the local comparisons agree. -/
theorem cechCocycleBundleSectionComparison_agree
    (p : (P).TotalSpace) (hp : p.proj ∈ A ∩ B) :
    (eA ⟨p, hp.1⟩).val = (eB ⟨p, hp.2⟩).val := by
  have hc := cechCocycleBundleRestrictedSectionHomeomorph_overlap_coordinate
    U hU g hg A sA hsA B sB hsB p hp.1 hp.2
  change δ₁ ⟨(sB ⟨p.proj, hp.2⟩, p), hsB _⟩ =
    δ₁ ⟨(sB ⟨p.proj, hp.2⟩, sA ⟨p.proj, hp.1⟩),
      (hsB ⟨p.proj, hp.2⟩).trans (hsA ⟨p.proj, hp.1⟩).symm⟩ *
      δ₁ ⟨(sA ⟨p.proj, hp.1⟩, p), hsA _⟩ at hc
  have ht := cechCocycleBundleRightTranslation_division V hV h hh
    ⟨(tB ⟨p.proj, hp.2⟩, tA ⟨p.proj, hp.1⟩), (htB ⟨p.proj, hp.2⟩).trans (htA ⟨p.proj, hp.1⟩).symm⟩
  rw [cechCocycleBundleSectionComparison_apply, cechCocycleBundleSectionComparison_apply]
  dsimp only at ht ⊢
  erw [← ht, cechCocycleBundleRightTranslation_mul, ← hseam p.proj hp.1 hp.2, ← hc]

/-- Matching section transitions glue to an equivariant homeomorphism of original total spaces. -/
@[expose] def cechCocycleBundleClosedCoverComparison
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ) :
    (P).TotalSpace ≃ₜ (Q).TotalSpace :=
  homeomorphOfClosedBaseCover ⟨(P).proj, (P).continuous_proj⟩
    ⟨(Q).proj, (Q).continuous_proj⟩ A B eA eB
    (cechCocycleBundleSectionComparison_proj U hU g hg V hV h hh A sA tA hsA htA)
    (cechCocycleBundleSectionComparison_agree U hU g hg V hV h hh
      A B sA sB tA tB hsA hsB htA htB hseam) hA hB hcover


variable (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)

/-- The glued comparison retains the section coordinates on the first closed set. -/
theorem cechCocycleBundleClosedCoverComparison_apply_left
    (p : {p : (P).TotalSpace // p.proj ∈ A}) :
    cechCocycleBundleClosedCoverComparison U hU g hg V hV h hh
      A B sA sB tA tB hsA hsB htA htB hseam hA hB hcover p.val = (eA p).val :=
  homeomorphOfClosedBaseCover_apply_left ⟨(P).proj, (P).continuous_proj⟩
    ⟨(Q).proj, (Q).continuous_proj⟩ A B eA eB _ _ hA hB hcover p

/-- The glued comparison retains the section coordinates on the second closed set. -/
theorem cechCocycleBundleClosedCoverComparison_apply_right
    (p : {p : (P).TotalSpace // p.proj ∈ B}) :
    cechCocycleBundleClosedCoverComparison U hU g hg V hV h hh
      A B sA sB tA tB hsA hsB htA htB hseam hA hB hcover p.val = (eB p).val :=
  homeomorphOfClosedBaseCover_apply_right ⟨(P).proj, (P).continuous_proj⟩
    ⟨(Q).proj, (Q).continuous_proj⟩ A B eA eB _ _ hA hB hcover p

/-- The actual global homeomorphism lies over the identity on the original base. -/
theorem cechCocycleBundleClosedCoverComparison_proj (p : (P).TotalSpace) :
    (cechCocycleBundleClosedCoverComparison U hU g hg V hV h hh
      A B sA sB tA tB hsA hsB htA htB hseam hA hB hcover p).proj = p.proj := by
  exact homeomorphOfClosedBaseCover_proj ⟨(P).proj, (P).continuous_proj⟩
    ⟨(Q).proj, (Q).continuous_proj⟩ A B eA eB _
    (cechCocycleBundleSectionComparison_proj U hU g hg V hV h hh B sB tB hsB htB)
    _ _ _ _ p

/-- The glued homeomorphism intertwines the original principal right actions. -/
theorem cechCocycleBundleClosedCoverComparison_equivariant (p : (P).TotalSpace) (a : G) :
    cechCocycleBundleClosedCoverComparison U hU g hg V hV h hh
        A B sA sB tA tB hsA hsB htA htB hseam hA hB hcover
        (cechCocycleBundleRightTranslation U hU g hg a p) =
      cechCocycleBundleRightTranslation V hV h hh a
        (cechCocycleBundleClosedCoverComparison U hU g hg V hV h hh
          A B sA sB tA tB hsA hsB htA htB hseam hA hB hcover p) := by
  have hp : p.proj ∈ A ∪ B := hcover.symm ▸ mem_univ p.proj
  rcases hp with hp | hp
  · rw [cechCocycleBundleClosedCoverComparison_apply_left U hU g hg V hV h hh
        A B sA sB tA tB hsA hsB htA htB hseam hA hB hcover
          ⟨cechCocycleBundleRightTranslation U hU g hg a p, hp⟩,
      cechCocycleBundleClosedCoverComparison_apply_left U hU g hg V hV h hh
        A B sA sB tA tB hsA hsB htA htB hseam hA hB hcover ⟨p, hp⟩]
    exact cechCocycleBundleSectionComparison_equivariant U hU g hg V hV h hh
      A sA tA hsA htA ⟨p, hp⟩ a
  · rw [cechCocycleBundleClosedCoverComparison_apply_right U hU g hg V hV h hh
        A B sA sB tA tB hsA hsB htA htB hseam hA hB hcover
          ⟨cechCocycleBundleRightTranslation U hU g hg a p, hp⟩,
      cechCocycleBundleClosedCoverComparison_apply_right U hU g hg V hV h hh
        A B sA sB tA tB hsA hsB htA htB hseam hA hB hcover ⟨p, hp⟩]
    exact cechCocycleBundleSectionComparison_equivariant U hU g hg V hV h hh
      B sB tB hsB htB ⟨p, hp⟩ a

end Smoothability
