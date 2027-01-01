/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RepresentedSectionMap
public import Smoothability.Topology.RepresentedSectionAtlas

/-! # Smooth original maps in the constructed represented section atlases

Original principal-evaluation equations give smoothness of the same map in the
selected atlases. The model map is real-linear, allowing quaternionic symmetry.
-/

public section
noncomputable section
open Bundle Set TopologicalSpace
open scoped Bundle Manifold ContDiff

namespace Smoothability

variable {K X ι G F₁ F₂ : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
  [TopologicalSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup F₁] [NormedSpace K F₁] [NormedSpace ℝ F₁] [IsScalarTower ℝ K F₁]
  [NormedAddCommGroup F₂] [NormedSpace K F₂] [NormedSpace ℝ F₂] [IsScalarTower ℝ K F₂]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  (U : ι → Opens X) (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (hU : (⋃ i, (U i : Set X)) = Set.univ)
  (ρ : G →ₜ* (F₁ →L[K] F₁)) (ρ' : G →ₜ* (F₂ →L[K] F₂))
  (V : X → Opens X) (hV : ∀ x, x ∈ V x)
  (σ : ∀ i, C(V i, (cechCocycleBundleCore U g hg hU).TotalSpace))
  (hσ : ∀ i (x : V i), (σ i x).proj = x.val)

local notation "W" => cechRepresentationVectorBundleCore U g hg hU ρ
local notation "W'" => cechRepresentationVectorBundleCore U g hg hU ρ'
local notation "A" => cechRepresentationSectionFiberBundle U g hg hU ρ V hV σ hσ
local notation "A'" => cechRepresentationSectionFiberBundle U g hg hU ρ' V hV σ hσ

/-- Exact original principal evaluation intertwining produces smoothness in the
constructed section atlases. Only the explicit transition maps need be smooth. -/
theorem contMDiff_cechRepresentationSectionMap
    (hρ : ∀ i j, ContMDiff IB 𝓘(ℝ, F₁ →L[K] F₁) ∞
      (cechRepresentationSectionTransition U g hg hU ρ V σ hσ i j))
    (hρ' : ∀ i j, ContMDiff IB 𝓘(ℝ, F₂ →L[K] F₂) ∞
      (cechRepresentationSectionTransition U g hg hU ρ' V σ hσ i j))
    (f : (W).TotalSpace → (W').TotalSpace) (hproj : ∀ p, (f p).proj = p.proj)
    (L : F₁ →L[ℝ] F₂)
    (hmap : ∀ i (x : V i) (v : F₁),
      f (cechRepresentationEvaluation U g hg hU ρ (σ i x, v)) =
        cechRepresentationEvaluation U g hg hU ρ' (σ i x, L v)) :
    let _ : FiberBundle F₁ (W).Fiber := A
    let _ : FiberBundle F₂ (W').Fiber := A'
    ContMDiff (IB.prod 𝓘(ℝ, F₁)) (IB.prod 𝓘(ℝ, F₂)) ∞ f := by
  let _ : FiberBundle F₁ (W).Fiber := A
  let _ : FiberBundle F₂ (W').Fiber := A'
  let _ : VectorBundle ℝ F₁ (W).Fiber :=
    cechRepresentationSectionRealVectorBundle U g hg hU ρ V hV σ hσ
  let _ : VectorBundle ℝ F₂ (W').Fiber :=
    cechRepresentationSectionRealVectorBundle U g hg hU ρ' V hV σ hσ
  let _ : ContMDiffVectorBundle ∞ F₁ (W).Fiber IB :=
    cechRepresentationSectionContMDiffVectorBundle U g hg hU ρ V hV σ hσ hρ
  let _ : ContMDiffVectorBundle ∞ F₂ (W').Fiber IB :=
    cechRepresentationSectionContMDiffVectorBundle U g hg hU ρ' V hV σ hσ hρ'
  let e (i : X) := cechRepresentationTrivializationOfSection U g hg hU ρ (V i) (σ i) (hσ i)
  let e' (i : X) := cechRepresentationTrivializationOfSection U g hg hU ρ' (V i) (σ i) (hσ i)
  let _ (i : X) : MemTrivializationAtlas (e i) := ⟨⟨i, rfl⟩⟩
  let _ (i : X) : MemTrivializationAtlas (e' i) := ⟨⟨i, rfl⟩⟩
  apply contMDiff_bundleMap_of_constant_coordinates f hproj e e'
    (fun x => ⟨x, hV x⟩) (fun _ => Set.Subset.rfl) (fun _ => L)
  intro i p hp
  exact congrArg Prod.snd (cechRepresentationTrivializationOfSection_map
    U g hg hU ρ ρ' (V i) (σ i) (hσ i) f L (hmap i) p ((e i).mem_source.mp hp))

end Smoothability
