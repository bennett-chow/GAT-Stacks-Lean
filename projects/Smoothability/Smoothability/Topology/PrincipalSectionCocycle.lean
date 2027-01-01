/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CocycleChartSection

/-! # Original principal transitions from continuous local sections

All sections take values in the SAME original cocycle total space. Division of
the target section into the source section gives the project convention
`sigma_i = sigma_j · l_ij`, hence `l_jk * l_ij = l_ik`. The new domains need
not cover the base or refine the original cover.
-/

public section
noncomputable section
open Bundle TopologicalSpace

namespace Smoothability

section General

variable {X ι κ G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]
  (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (V : κ → Opens X)
  (σ : ∀ i, C(V i, (cechCocycleBundleCore U g hg hU).TotalSpace))
  (hσ : ∀ i (x : V i), (σ i x).proj = x.val)

/-- The continuous overlap coordinate taking the target section to the source
section, using division in the original principal bundle. -/
@[expose] def cechCocycleBundleSectionCochain :
    CechContinuousCochain (fun i => (V i : Set X)) G 1 :=
  fun a => cechCocycleBundleDivisionOfMaps U hU g hg
    ((σ (a 1)).comp ⟨fun x : cechOverlap (fun i => (V i : Set X)) a =>
      ⟨x.val, x.property 1⟩, continuous_subtype_val.subtype_mk _⟩)
    ((σ (a 0)).comp ⟨fun x : cechOverlap (fun i => (V i : Set X)) a =>
      ⟨x.val, x.property 0⟩, continuous_subtype_val.subtype_mk _⟩)
    (fun x => (hσ (a 1) ⟨x.val, x.property 1⟩).trans
      (hσ (a 0) ⟨x.val, x.property 0⟩).symm)

/-- The constructed coordinate satisfies the actual original right-action
equation on every original double intersection. -/
theorem cechCocycleBundleSectionCochain_action
    (a : Fin 2 → κ) (x : cechOverlap (fun i => (V i : Set X)) a) :
    cechCocycleBundleRightTranslation U hU g hg
      (cechCocycleBundleSectionCochain U hU g hg V σ hσ a x)
      (σ (a 1) ⟨x.val, x.property 1⟩) = σ (a 0) ⟨x.val, x.property 0⟩ := by
  unfold cechCocycleBundleSectionCochain
  exact cechCocycleBundleRightTranslation_divisionOfMaps U hU g hg _ _ _ x

/-- Associativity and freeness of the SAME original principal action give the
Čech cocycle law, without an additional transition-compatibility premise. -/
theorem cechCocycleBundleSectionCochain_isCocycle :
    IsCechOneCocycle (fun i => (V i : Set X))
      (cechCocycleBundleSectionCochain U hU g hg V σ hσ) := by
  let l := cechCocycleBundleSectionCochain U hU g hg V σ hσ
  change IsCechOneCocycle (fun i => (V i : Set X)) l
  intro a x
  let x12 := cechOverlapMap (fun i => (V i : Set X)) (0 : Fin 3).succAbove a x
  let x01 := cechOverlapMap (fun i => (V i : Set X)) (2 : Fin 3).succAbove a x
  let x02 := cechOverlapMap (fun i => (V i : Set X)) (1 : Fin 3).succAbove a x
  let l12 := l (a ∘ (0 : Fin 3).succAbove) x12
  let l01 := l (a ∘ (2 : Fin 3).succAbove) x01
  let l02 := l (a ∘ (1 : Fin 3).succAbove) x02
  let p0 := σ (a 0) ⟨x.val, x.property 0⟩
  let p1 := σ (a 1) ⟨x.val, x.property 1⟩
  let p2 := σ (a 2) ⟨x.val, x.property 2⟩
  let ρ := cechCocycleBundleRightTranslation U hU g hg
  have h12 : ρ l12 p2 = p1 :=
    cechCocycleBundleSectionCochain_action U hU g hg V σ hσ
      (a ∘ (0 : Fin 3).succAbove) x12
  have h01 : ρ l01 p1 = p0 :=
    cechCocycleBundleSectionCochain_action U hU g hg V σ hσ
      (a ∘ (2 : Fin 3).succAbove) x01
  have h02 : ρ l02 p2 = p0 :=
    cechCocycleBundleSectionCochain_action U hU g hg V σ hσ
      (a ∘ (1 : Fin 3).succAbove) x02
  change l12 * l01 = l02
  apply cechCocycleBundleRightTranslation_free U hU g hg p2
  calc
    ρ (l12 * l01) p2 = ρ l01 (ρ l12 p2) :=
      (cechCocycleBundleRightTranslation_mul U hU g hg l12 l01 p2).symm
    _ = ρ l01 p1 := congrArg (ρ l01) h12
    _ = p0 := h01
    _ = ρ l02 p2 := h02.symm

end General

section OriginalCharts
universe u
variable {X ι G : Type u} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]
  (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)

/-- For the actual unit sections of the original charts, the constructed
continuous cochain recovers the original cocycle itself, with the same order. -/
theorem cechCocycleBundleSectionCochain_chartSections :
    cechCocycleBundleSectionCochain U hU g hg U
      (fun i => cechCocycleBundleChartSection U hU g hg i)
      (fun i x => cechCocycleBundleChartSection_proj U hU g hg i x) = g := by
  funext a
  apply ContinuousMap.ext
  intro x
  apply cechCocycleBundleRightTranslation_free U hU g hg
    (cechCocycleBundleChartSection U hU g hg (a 1) ⟨x.val, x.property 1⟩)
  have hnew := cechCocycleBundleSectionCochain_action U hU g hg U
    (fun i => cechCocycleBundleChartSection U hU g hg i)
    (fun i x => cechCocycleBundleChartSection_proj U hU g hg i x) a x
  have hold := cechCocycleBundleChartSection_transition U hU g hg
    (a 0) (a 1) x.val (x.property 0) (x.property 1)
  rw [cechTransitionAt_eq_cochain U g a x] at hold
  exact hnew.trans hold

end OriginalCharts
end Smoothability
