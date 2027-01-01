/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-! # Initial smoothness for the existing embedded-manifold structure

A continuous map into a boundaryless manifold is smooth if its composite with a
smooth differential immersion into a finite-dimensional normed space is smooth.
The proof uses the existing atlas, its genuine local inverse, and the model-space
immersion theorem. It does not require a remembered slice-chart witness.

For an embedded subgroup of units, the ambient map is the literal composite of
the two subtype inclusions. The subgroup's supplied atlas remains unchanged;
continuity of the corestriction follows from the original subspace topology.
-/

public section
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff

namespace Smoothability

section InitialSmoothness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {j : N → F} {f : M → N} {x : M}

/-- A differential immersion into finite-dimensional ambient coordinates detects smoothness
on the original boundaryless manifold, provided the lifted map is continuous. -/
theorem contMDiffAt_of_comp_differentialImmersion
    (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) n j)
    (hdj : IsDiffImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) j (f x))
    (hn : 1 ≤ n) (hf : ContinuousAt f x)
    (hcomp : ContMDiffAt I 𝓘(ℝ, F) n (j ∘ f) x) :
    ContMDiffAt I 𝓘(ℝ, E) n f x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  let e := chartAt E (f x)
  have he : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) n e (f x) :=
    e.isLocalDiffeomorphAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (f x)) (mem_chart_source E (f x))
  let g : E → F := j ∘ he.localInverse
  have hg : ContDiffOn ℝ n g he.localInverse.source :=
    contMDiffOn_iff_contDiffOn.mp (hj.comp_contMDiffOn he.contMDiffOn_localInverse)
  have hinv : he.localInverse (e (f x)) = f x :=
    he.localInverse_left_inv he.localInverse_mem_target
  have hdj' : IsDiffImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) j
      (he.localInverse (e (f x))) := by
    rw [hinv]
    exact hdj
  have hdg : IsDiffImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) g (e (f x)) :=
    hdj'.comp (he.localInverse_isLocalDiffeomorphAt.isDiffImmersionAt hn0)
  have hderiv : Injective (fderiv ℝ g (e (f x))) := by
    intro u v huv
    have h := hdg.mfderiv_injective
      (a₁ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (f x))).symm u)
      (a₂ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (f x))).symm v) (by
        simp only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, huv])
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (f x))).symm.injective h
  have himm : IsImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) n g (e (f x)) :=
    (hg.isImmersionAt_iff_injective_fderiv he.localInverse.open_source
      he.localInverse_mem_source hn).mpr hderiv
  have heq : g ∘ (e ∘ f) =ᶠ[𝓝 x] j ∘ f :=
    (he.localInverse_eventuallyEq_left.comp_tendsto hf).fun_comp j
  have hcharts : ContMDiffAt I 𝓘(ℝ, E) n (e ∘ f) x :=
    (ContMDiffAt.iff_comp_isImmersionAt (I := I) (f := e ∘ f) (x := x) himm).mpr
      ⟨he.contMDiffAt.continuousAt.comp hf, hcomp.congr_of_eventuallyEq heq⟩
  exact (he.contMDiffAt_localInverse.comp x hcharts).congr_of_eventuallyEq
    (he.localInverse_eventuallyEq_left.comp_tendsto hf).symm

/-- Global initial smoothness uses the same original manifold structure at every point. -/
theorem contMDiff_of_comp_differentialImmersion
    (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) n j)
    (hdj : ∀ y, IsDiffImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) j y)
    (hn : 1 ≤ n) (hf : Continuous f)
    (hcomp : ContMDiff I 𝓘(ℝ, F) n (j ∘ f)) :
    ContMDiff I 𝓘(ℝ, E) n f :=
  fun x => contMDiffAt_of_comp_differentialImmersion hj (hdj (f x)) hn
    hf.continuousAt (hcomp x)

/-- The open-set version requires no arbitrary-set immersion cancellation theorem. -/
theorem contMDiffOn_of_comp_differentialImmersion
    (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) n j)
    (hdj : ∀ y, IsDiffImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) j y)
    (hn : 1 ≤ n) {s : Set M} (hs : IsOpen s) (hf : ContinuousOn f s)
    (hcomp : ContMDiffOn I 𝓘(ℝ, F) n (j ∘ f) s) :
    ContMDiffOn I 𝓘(ℝ, E) n f s := by
  intro x hx
  exact (contMDiffAt_of_comp_differentialImmersion hj (hdj (f x)) hn
    (hf.continuousAt (hs.mem_nhds hx))
    (hcomp.contMDiffAt (hs.mem_nhds hx))).contMDiffWithinAt

end InitialSmoothness

section UnitsSubgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Subgroup Aˣ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

local instance : CompleteSpace A := FiniteDimensional.complete ℝ A

/-- Ambient algebra smoothness gives smoothness into the exact embedded subgroup atlas.
The continuity of this original corestriction is derived from the inherited topology. -/
theorem embeddedUnitsSubgroup_contMDiff_of_ambient
    (d : TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, A) K E)
    (f : M → K)
    (hf : ContMDiff I 𝓘(ℝ, A) ∞ (fun x => ((f x : Aˣ) : A))) :
    let _ : ChartedSpace E K := d.chartedSpace
    ContMDiff I 𝓘(ℝ, E) ∞ f := by
  let _ : ChartedSpace E K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E) ∞ K := d.lieGroup
  have hval (u : Aˣ) :
      IsLocalDiffeomorphAt 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ (Units.val : Aˣ → A) u := by
    have h : IsLocalDiffeomorphAt 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ (chartAt A u) u :=
      (chartAt A u).isLocalDiffeomorphAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas u) (mem_chart_source A u)
    have heq : (chartAt A u : Aˣ → A) = Units.val :=
      funext fun _ => Units.chartAt_apply
    rwa [heq] at h
  have hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ (fun k : K => ((k : Aˣ) : A)) :=
    Units.contMDiff_val.comp d.contMDiff_subtypeVal
  have hdj (k : K) : IsDiffImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, A)
      (fun k : K => ((k : Aˣ) : A)) k :=
    ((hval (k : Aˣ)).isDiffImmersionAt (by simp)).comp (d.isDiffImmersionAt_subtypeVal k)
  have hfu : Continuous (fun x => (f x : Aˣ)) :=
    Units.isOpenEmbedding_val.isEmbedding.isInducing.continuous_iff.mpr hf.continuous
  have hfc : Continuous f := hfu.subtype_mk fun x => (f x).property
  exact contMDiff_of_comp_differentialImmersion hj hdj (by simp) hfc hf

end UnitsSubgroup

end Smoothability
