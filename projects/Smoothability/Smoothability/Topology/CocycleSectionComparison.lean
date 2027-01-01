/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.CocycleRestrictedSection
/-! # Comparing actual restricted principal bundles using continuous sections. -/
public section
noncomputable section
open Bundle Set TopologicalSpace
namespace Smoothability
variable {X ι κ G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]
  (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = univ)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (V : κ → Opens X) (hV : ⋃ i, (V i : Set X) = univ)
  (h : CechContinuousCochain (fun i => (V i : Set X)) G 1)
  (hh : IsCechOneCocycle (fun i => (V i : Set X)) h)
local notation "P" => cechCocycleBundleCore U g hg hU
local notation "Q" => cechCocycleBundleCore V h hh hV
local notation "ρ₁" => cechCocycleBundleRightTranslation U hU g hg
local notation "ρ₂" => cechCocycleBundleRightTranslation V hV h hh
variable (A : Set X) (s : C(A, (cechCocycleBundleCore U g hg hU).TotalSpace))
  (t : C(A, (cechCocycleBundleCore V h hh hV).TotalSpace))
  (hs : ∀ x, (s x).proj = x.val) (ht : ∀ x, (t x).proj = x.val)

/-- Identify original principal bundle restrictions by their section coordinates. -/
@[expose] def cechCocycleBundleSectionComparison :
    {p : (P).TotalSpace // p.proj ∈ A} ≃ₜ {q : (Q).TotalSpace // q.proj ∈ A} :=
  (cechCocycleBundleRestrictedSectionHomeomorph U hU g hg A s hs).symm.trans
    (cechCocycleBundleRestrictedSectionHomeomorph V hV h hh A t ht)

/-- The comparison uses original continuous division and the original right action. -/
theorem cechCocycleBundleSectionComparison_apply
    (p : {p : (P).TotalSpace // p.proj ∈ A}) :
    (cechCocycleBundleSectionComparison U hU g hg V hV h hh A s t hs ht p).val =
      ρ₂ (cechCocycleBundleDivision U hU g hg
        ⟨(s ⟨p.val.proj, p.property⟩, p.val), hs ⟨p.val.proj, p.property⟩⟩)
        (t ⟨p.val.proj, p.property⟩) := rfl

/-- Section comparison preserves the original base point. -/
theorem cechCocycleBundleSectionComparison_proj
    (p : {p : (P).TotalSpace // p.proj ∈ A}) :
    (cechCocycleBundleSectionComparison U hU g hg V hV h hh A s t hs ht p).val.proj =
      p.val.proj := ht ⟨p.val.proj, p.property⟩

/-- Section comparison intertwines the actual principal actions. -/
theorem cechCocycleBundleSectionComparison_equivariant
    (p : {p : (P).TotalSpace // p.proj ∈ A}) (a : G) :
    (cechCocycleBundleSectionComparison U hU g hg V hV h hh A s t hs ht
      ⟨ρ₁ a p.val, p.property⟩).val =
      ρ₂ a (cechCocycleBundleSectionComparison U hU g hg V hV h hh A s t hs ht p).val := by
  rw [cechCocycleBundleSectionComparison_apply, cechCocycleBundleSectionComparison_apply]
  let x : A := ⟨p.val.proj, p.property⟩
  change ρ₂ ((id (α := G) (s x).2)⁻¹ * ((id (α := G) p.val.2) * a)) (t x) =
    ρ₂ a (ρ₂ ((id (α := G) (s x).2)⁻¹ * (id (α := G) p.val.2)) (t x))
  rw [← mul_assoc, cechCocycleBundleRightTranslation_mul]

end Smoothability
