/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RepresentedSectionTrivialization
public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! # Constant-coordinate maps in selected original bundle charts

The smoothness criterion uses the supplied smooth vector-bundle structures and
explicit membership of the selected charts in their atlases. It installs no atlas
and makes no smoothness assertion about earlier continuous trivializations.
The represented-chart equation is derived from original principal evaluation.
-/

public section
noncomputable section
open Bundle Set TopologicalSpace
open scoped Bundle Manifold ContDiff Topology

namespace Smoothability

section SelectedCharts

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ E₂ : B → Type*}
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, TopologicalSpace (E₁ x)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, AddCommMonoid (E₁ x)] [∀ x, AddCommMonoid (E₂ x)]
  [∀ x, Module 𝕜 (E₁ x)] [∀ x, Module 𝕜 (E₂ x)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂]
  [VectorBundle 𝕜 F₁ E₁] [VectorBundle 𝕜 F₂ E₂]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB]

/-- An original map with constant linear coordinates in two selected smooth
charts is smooth throughout the source chart. Continuity of the map is derived. -/
theorem contMDiffOn_bundleMap_of_constant_coordinates
    (f : TotalSpace F₁ E₁ → TotalSpace F₂ E₂)
    (hproj : ∀ p, (f p).proj = p.proj)
    (e : Trivialization F₁ (π F₁ E₁)) (e' : Trivialization F₂ (π F₂ E₂))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    (hbase : e.baseSet ⊆ e'.baseSet) (L : F₁ →L[𝕜] F₂)
    (hcoord : ∀ p ∈ e.source, (e' (f p)).2 = L (e p).2) :
    ContMDiffOn (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n f e.source := by
  have hmap : MapsTo f e.source e'.source := by
    intro p hp
    apply e'.mem_source.mpr
    rw [hproj]
    exact hbase (e.mem_source.mp hp)
  apply (e'.contMDiffOn_iff hmap).mpr
  refine ⟨(contMDiff_proj E₁).contMDiffOn.congr (fun p _ => hproj p), ?_⟩
  have he : ContMDiffOn (IB.prod 𝓘(𝕜, F₁)) 𝓘(𝕜, F₁) n
      (fun p => (e p).2) e.source :=
    contMDiff_snd.comp_contMDiffOn (e.contMDiffOn (IB := IB) (n := n))
  exact (L.contMDiff.comp_contMDiffOn he).congr hcoord

/-- A cover by selected charts with constant linear coordinate formulas makes
the same original total-space map smooth globally. The linear map may vary by chart. -/
theorem contMDiff_bundleMap_of_constant_coordinates
    {ι : Type*} (f : TotalSpace F₁ E₁ → TotalSpace F₂ E₂)
    (hproj : ∀ p, (f p).proj = p.proj)
    (e : ι → Trivialization F₁ (π F₁ E₁))
    (e' : ι → Trivialization F₂ (π F₂ E₂))
    [∀ i, MemTrivializationAtlas (e i)] [∀ i, MemTrivializationAtlas (e' i)]
    (hcover : ∀ x : B, ∃ i, x ∈ (e i).baseSet)
    (hbase : ∀ i, (e i).baseSet ⊆ (e' i).baseSet)
    (L : ι → F₁ →L[𝕜] F₂)
    (hcoord : ∀ i p, p ∈ (e i).source → (e' i (f p)).2 = L i (e i p).2) :
    ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n f := by
  intro p
  obtain ⟨i, hi⟩ := hcover p.proj
  have hp : p ∈ (e i).source := (e i).mem_source.mpr hi
  exact ((contMDiffOn_bundleMap_of_constant_coordinates
    f hproj (e i) (e' i) (hbase i) (L i) (hcoord i)) p hp).contMDiffAt
      ((e i).open_source.mem_nhds hp)

end SelectedCharts

section PrincipalEvaluation

variable {𝕜 X ι G F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  (U : ι → Opens X) (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (hU : (⋃ i, (U i : Set X)) = Set.univ)
  (ρ : G →ₜ* (F₁ →L[𝕜] F₁)) (ρ' : G →ₜ* (F₂ →L[𝕜] F₂))

local notation "Z" => cechCocycleBundleCore U g hg hU
local notation "W" => cechRepresentationVectorBundleCore U g hg hU ρ
local notation "W'" => cechRepresentationVectorBundleCore U g hg hU ρ'

/-- Intertwining original principal evaluation forces the constant-coordinate
formula in the charts of any actual common section. The model map may be semilinear. -/
theorem cechRepresentationTrivializationOfSection_map
    (V : Opens X) (σ : C(V, (Z).TotalSpace)) (hσ : ∀ x : V, (σ x).proj = x.val)
    (f : (W).TotalSpace → (W').TotalSpace) (L : F₁ → F₂)
    (hmap : ∀ (x : V) (v : F₁),
      f (cechRepresentationEvaluation U g hg hU ρ (σ x, v)) =
        cechRepresentationEvaluation U g hg hU ρ' (σ x, L v))
    (p : (W).TotalSpace) (hp : p.proj ∈ V) :
    cechRepresentationTrivializationOfSection U g hg hU ρ' V σ hσ (f p) =
      (p.proj, L ((cechRepresentationTrivializationOfSection U g hg hU ρ V σ hσ p).2)) := by
  let e := cechRepresentationTrivializationOfSection U g hg hU ρ V σ hσ
  let e' := cechRepresentationTrivializationOfSection U g hg hU ρ' V σ hσ
  let x : V := ⟨p.proj, hp⟩
  let v := (e p).2
  have hrep : cechRepresentationEvaluation U g hg hU ρ (σ x, v) = p := by
    rw [← cechRepresentationTrivializationOfSection_symm_apply U g hg hU ρ V σ hσ]
    change e.toOpenPartialHomeomorph.symm (p.proj, (e p).2) = p
    rw [e.mk_proj_snd' hp]
    exact e.symm_apply_apply (e.mem_source.mpr hp)
  calc
    e' (f p) = e' (f (cechRepresentationEvaluation U g hg hU ρ (σ x, v))) :=
      congrArg (fun q => e' (f q)) hrep.symm
    _ = e' (cechRepresentationEvaluation U g hg hU ρ' (σ x, L v)) :=
      congrArg e' (hmap x v)
    _ = (p.proj, L ((e p).2)) :=
      cechRepresentationTrivializationOfSection_evaluation U g hg hU ρ' V σ hσ x (L v)

end PrincipalEvaluation
end Smoothability
