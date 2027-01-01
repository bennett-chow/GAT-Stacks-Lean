/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RepresentedSectionTrivialization
public import Smoothability.Topology.VectorBundleRestrictScalars
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Selected section atlases on the original represented bundle

All charts are genuine trivializations for the already existing total-space
topology. Only the designated atlas changes. Real smoothness is supplied by
the concrete represented principal divisions on the new open intersections.
-/

public section
noncomputable section
open Bundle Set TopologicalSpace
open scoped Topology Manifold ContDiff

namespace Smoothability

variable {𝕜 X ι G F : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (U : ι → Opens X)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (hU : (⋃ i, (U i : Set X)) = Set.univ)
  (ρ : G →ₜ* (F →L[𝕜] F))
  (V : X → Opens X) (hV : ∀ x, x ∈ V x)
  (σ : ∀ i, C(V i, (cechCocycleBundleCore U g hg hU).TotalSpace))
  (hσ : ∀ i (x : V i), (σ i x).proj = x.val)

local notation "W" => cechRepresentationVectorBundleCore U g hg hU ρ
local notation "T(" i ")" =>
  cechRepresentationTrivializationOfSection U g hg hU ρ (V i) (σ i) (hσ i)

/-- The concrete continuous represented transition on the new original-base
overlap. Its principal division is target section inverse times source section. -/
@[expose] def cechRepresentationSectionTransition (i j : X) :
    C(↥(V i ⊓ V j), F →L[𝕜] F) :=
  (⟨ρ, ρ.continuous⟩ : C(G, F →L[𝕜] F)).comp
    (cechCocycleBundleDivisionOfMaps U hU g hg
      ((σ j).comp ⟨fun x : ↥(V i ⊓ V j) => ⟨x.val, x.property.2⟩,
        continuous_subtype_val.subtype_mk _⟩)
      ((σ i).comp ⟨fun x : ↥(V i ⊓ V j) => ⟨x.val, x.property.1⟩,
        continuous_subtype_val.subtype_mk _⟩)
      (fun x => (hσ j ⟨x.val, x.property.2⟩).trans
        (hσ i ⟨x.val, x.property.1⟩).symm))

/-- The new actual coordinate change is precisely the represented division. -/
theorem cechRepresentationSectionTransition_eq_coordChangeL
    (i j : X) (x : ↥(V i ⊓ V j)) :
    (T(i).coordChangeL 𝕜 T(j) x.val : F →L[𝕜] F) =
      cechRepresentationSectionTransition U g hg hU ρ V σ hσ i j x :=
  cechRepresentationTrivializationOfSection_coordChangeL U g hg hU ρ
    (V i) (σ i) (hσ i) (V j) (σ j) (hσ j) x.val x.property.1 x.property.2

/-- Actual operator coordinate changes are continuous on the entire overlap. -/
theorem continuousOn_cechRepresentationSection_coordChangeL (i j : X) :
    ContinuousOn (fun x => (T(i).coordChangeL 𝕜 T(j) x : F →L[𝕜] F))
      (T(i).baseSet ∩ T(j).baseSet) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : ↥(V i ⊓ V j) =>
    (T(i).coordChangeL 𝕜 T(j) x.val : F →L[𝕜] F))
  apply (cechRepresentationSectionTransition U g hg hU ρ V σ hσ i j).continuous.congr
  intro x
  exact (cechRepresentationSectionTransition_eq_coordChangeL U g hg hU ρ V σ hσ i j x).symm

/-- Select the section charts as a fibre-bundle atlas on the SAME represented
fibre family and the SAME original total-space topology. -/
@[expose, instance_reducible] def cechRepresentationSectionFiberBundle :
    FiberBundle F (W).Fiber where
  totalSpaceMk_isInducing' := FiberBundle.totalSpaceMk_isInducing F (W).Fiber
  trivializationAtlas' := Set.range fun i => T(i)
  trivializationAt' := fun x => T(x)
  mem_baseSet_trivializationAt' := hV
  trivialization_mem_atlas' := fun x => ⟨x, rfl⟩

local notation "A" => cechRepresentationSectionFiberBundle U g hg hU ρ V hV σ hσ

/-- Preferred charts are the actual supplied section charts. -/
theorem cechRepresentationSectionFiberBundle_trivializationAt (x : X) :
    let _ : FiberBundle F (W).Fiber := A
    trivializationAt F (W).Fiber x = T(x) := rfl

/-- The selected atlas consists exactly of those section charts. -/
theorem cechRepresentationSectionFiberBundle_atlas :
    (A).trivializationAtlas' = Set.range fun i => T(i) := rfl

/-- The selected original-space atlas is a vector bundle over the original
representation scalar field. -/
theorem cechRepresentationSectionVectorBundle :
    let _ : FiberBundle F (W).Fiber := A
    VectorBundle 𝕜 F (W).Fiber := by
  let _ : FiberBundle F (W).Fiber := A
  exact {
    trivialization_linear' := by
      intro e he
      obtain ⟨i, rfl⟩ := he.out
      infer_instance
    continuousOn_coordChange' := by
      intro e e' he he'
      obtain ⟨i, rfl⟩ := he.out
      obtain ⟨j, rfl⟩ := he'.out
      exact continuousOn_cechRepresentationSection_coordChangeL U g hg hU ρ V σ hσ i j }

section RealScalars

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- The original represented fibre inherits its model's real scalar action. -/
instance cechRepresentationFiberModule_real (x : X) : Module ℝ ((W).Fiber x) :=
  inferInstanceAs (Module ℝ F)

/-- The inherited real action is compatible with the original representation scalars. -/
instance cechRepresentationFiberScalarTower_real (x : X) :
    IsScalarTower ℝ 𝕜 ((W).Fiber x) := inferInstanceAs (IsScalarTower ℝ 𝕜 F)

/-- Original scalar-linear section coordinates also preserve the original real
scalar action; no new fibre module or new chart is introduced. -/
instance cechRepresentationTrivializationOfSection_isLinear_real
    (V₀ : Opens X) (σ₀ : C(V₀, (cechCocycleBundleCore U g hg hU).TotalSpace))
    (hσ₀ : ∀ x : V₀, (σ₀ x).proj = x.val) :
    (cechRepresentationTrivializationOfSection U g hg hU ρ V₀ σ₀ hσ₀).IsLinear ℝ :=
  trivialization_isLinear_restrictScalars ℝ 𝕜 F (W).Fiber
    (cechRepresentationTrivializationOfSection U g hg hU ρ V₀ σ₀ hσ₀)

/-- Real coordinate changes are literal scalar restrictions of the original
represented operators, on the actual open intersection. -/
theorem cechRepresentationSectionTransition_eq_coordChangeL_real
    (i j : X) (x : ↥(V i ⊓ V j)) :
    (T(i).coordChangeL ℝ T(j) x.val : F →L[ℝ] F) =
      (cechRepresentationSectionTransition U g hg hU ρ V σ hσ i j x).restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  calc
    T(i).coordChangeL ℝ T(j) x.val v = T(i).coordChangeL 𝕜 T(j) x.val v := by
      rw [Bundle.Trivialization.coordChangeL_apply' (R := ℝ) _ _
        ⟨x.property.1, x.property.2⟩,
        Bundle.Trivialization.coordChangeL_apply' (R := 𝕜) _ _
          ⟨x.property.1, x.property.2⟩]
    _ = (cechRepresentationSectionTransition U g hg hU ρ V σ hσ i j x) v :=
      congrArg (fun L : F →L[𝕜] F => L v)
        (cechRepresentationSectionTransition_eq_coordChangeL U g hg hU ρ V σ hσ i j x)

/-- The same selected atlas is a real vector bundle, with the original real
scalar action inherited from the representation scalar tower. -/
theorem cechRepresentationSectionRealVectorBundle :
    let _ : FiberBundle F (W).Fiber := A
    VectorBundle ℝ F (W).Fiber := by
  let _ : FiberBundle F (W).Fiber := A
  let _ : VectorBundle 𝕜 F (W).Fiber :=
    cechRepresentationSectionVectorBundle U g hg hU ρ V hV σ hσ
  exact vectorBundle_restrictScalars ℝ 𝕜 F (W).Fiber

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB X]

/-- Smoothness of the concrete represented divisions on the new intersections
gives a smooth real vector-bundle atlas on the original represented total space.
There is no premise that the original stored cocycle or original charts are smooth. -/
theorem cechRepresentationSectionContMDiffVectorBundle
    (hsmooth : ∀ i j, ContMDiff IB 𝓘(ℝ, F →L[𝕜] F) ∞
      (cechRepresentationSectionTransition U g hg hU ρ V σ hσ i j)) :
    let _ : FiberBundle F (W).Fiber := A
    let _ : VectorBundle ℝ F (W).Fiber :=
      cechRepresentationSectionRealVectorBundle U g hg hU ρ V hV σ hσ
    ContMDiffVectorBundle ∞ F (W).Fiber IB := by
  let _ : FiberBundle F (W).Fiber := A
  let _ : VectorBundle ℝ F (W).Fiber :=
    cechRepresentationSectionRealVectorBundle U g hg hU ρ V hV σ hσ
  constructor
  intro e e' he he'
  obtain ⟨i, rfl⟩ := he.out
  obtain ⟨j, rfl⟩ := he'.out
  have hrestrict : ContMDiff 𝓘(ℝ, F →L[𝕜] F) 𝓘(ℝ, F →L[ℝ] F) ∞
      (ContinuousLinearMap.restrictScalarsL 𝕜 F F ℝ ℝ) :=
    ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := F →L[𝕜] F) (F := F →L[ℝ] F)
      (ContinuousLinearMap.restrictScalarsL 𝕜 F F ℝ ℝ)
  have hc := hrestrict.comp (hsmooth i j)
  have hread : ContMDiff IB 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun x : ↥(V i ⊓ V j) => (T(i).coordChangeL ℝ T(j) x.val : F →L[ℝ] F)) := by
    apply hc.congr
    intro x
    exact cechRepresentationSectionTransition_eq_coordChangeL_real U g hg hU ρ V σ hσ i j x
  intro x hx
  exact ((contMDiffAt_subtype_iff (U := V i ⊓ V j)
    (f := fun y : X => (T(i).coordChangeL ℝ T(j) y : F →L[ℝ] F))).mp
      (hread ⟨x, hx⟩)).contMDiffWithinAt

end RealScalars
end Smoothability
