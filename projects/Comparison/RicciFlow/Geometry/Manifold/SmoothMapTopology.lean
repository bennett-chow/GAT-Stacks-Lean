/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The smooth topology on scalar functions on a manifold

On the existing bundled smooth-map type, the smooth topology is the initial topology of all
coordinate derivatives into continuous maps on chart targets, with their compact-open topology.
Charts range over the maximal smooth atlas. Thus every coordinate derivative is controlled
uniformly on every compact subset of its domain.
-/

@[expose] public section

noncomputable section

open Set Topology ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace SmoothMapTopology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A chart in the maximal smooth atlas of a boundaryless real manifold. -/
abbrev Chart (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  {e : OpenPartialHomeomorph M E // e ∈ maximalAtlas 𝓘(ℝ, E) ∞ M}

/-- A smooth scalar function written in a smooth chart is smooth on the chart target. -/
theorem contDiffOn_chart (e : Chart E M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ContDiffOn ℝ ∞ (f ∘ e.val.symm) e.val.target :=
  (f.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas e.prop)).contDiffOn

/-- The genuine `j`th derivative of a smooth scalar function in a smooth chart, bundled as a
continuous map on the open chart target. The target carries the compact-open topology. -/
def chartJet (e : Chart E M) (j : ℕ) :
    C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C(e.val.target, E [×j]→L[ℝ] ℝ) where
  toFun f := ⟨fun x => iteratedFDerivWithin ℝ j (f ∘ e.val.symm) e.val.target x,
    continuousOn_iff_continuous_domRestrict.mp <|
      (contDiffOn_chart e f).continuousOn_iteratedFDerivWithin (by simp)
        e.val.open_target.uniqueDiffOn⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    exact iteratedFDerivWithin_add_apply
      ((contDiffOn_chart e f).of_le (by simp) x x.prop)
      ((contDiffOn_chart e g).of_le (by simp) x x.prop)
      e.val.open_target.uniqueDiffOn x.prop
  map_smul' a f := by
    apply ContinuousMap.ext
    intro x
    exact iteratedFDerivWithin_const_smul_apply
      ((contDiffOn_chart e f).of_le (by simp) x x.prop)
      e.val.open_target.uniqueDiffOn x.prop

@[simp]
theorem chartJet_apply (e : Chart E M) (j : ℕ) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (x : e.val.target) :
    chartJet e j f x = iteratedFDerivWithin ℝ j (f ∘ e.val.symm) e.val.target x :=
  rfl

/-- The smooth topology: compact-open convergence of every coordinate derivative in every
smooth chart, on the existing bundled smooth-map carrier. -/
instance instTopologicalSpace : TopologicalSpace C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
  ⨅ (e : Chart E M) (j : ℕ), TopologicalSpace.induced (chartJet e j) inferInstance

/-- Universal property of the smooth topology, for an arbitrary topological parameter space. -/
theorem continuous_iff_chartJet {P : Type*} [TopologicalSpace P]
    (F : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    Continuous F ↔ ∀ (e : Chart E M) (j : ℕ), Continuous fun p => chartJet e j (F p) := by
  change Continuous[_, ⨅ (e : Chart E M) (j : ℕ),
    TopologicalSpace.induced (chartJet e j) inferInstance] F ↔ _
  simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]

/-- Every chart derivative is continuous for the smooth topology. -/
theorem continuous_chartJet (e : Chart E M) (j : ℕ) : Continuous (chartJet e j) :=
  (continuous_iff_chartJet id).mp continuous_id e j

/-- In finite dimensions, smooth parameter dependence is equivalent to joint continuity of
all coordinate derivatives. The parameter space is arbitrary, not merely sequential. -/
theorem continuous_iff_joint_chartJet [FiniteDimensional ℝ E]
    {P : Type*} [TopologicalSpace P] (F : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    Continuous F ↔ ∀ (e : Chart E M) (j : ℕ),
      Continuous fun z : P × e.val.target => chartJet e j (F z.1) z.2 := by
  rw [continuous_iff_chartJet]
  apply forall_congr'
  intro e
  let : LocallyCompactSpace e.val.target :=
    e.val.open_target.isOpenEmbedding_subtypeVal.locallyCompactSpace
  apply forall_congr'
  intro j
  exact ⟨fun h => h.comp continuous_fst |>.eval continuous_snd,
    fun h => ContinuousMap.continuous_of_continuous_uncurry (fun p => chartJet e j (F p)) h⟩

/-- Forget the higher derivatives of a bundled smooth scalar function. -/
def toContinuousMap (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : C(M, ℝ) :=
  ⟨f, f.contMDiff.continuous⟩

@[simp]
theorem toContinuousMap_apply (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    toContinuousMap f x = f x := rfl

private theorem continuousOn_eval_chart [FiniteDimensional ℝ E] (e : Chart E M) :
    ContinuousOn (fun z : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × M => z.1 z.2)
      (Prod.snd ⁻¹' e.val.source) := by
  let : LocallyCompactSpace e.val.target :=
    e.val.open_target.isOpenEmbedding_subtypeVal.locallyCompactSpace
  apply continuousOn_iff_continuous_domRestrict.mpr
  let c : (Prod.snd ⁻¹' e.val.source : Set (C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × M)) →
      e.val.target := fun z => ⟨e.val z.val.2, e.val.map_source z.prop⟩
  have hc : Continuous c :=
    (e.val.continuousOn.comp_continuous continuous_subtype_val.snd
      (fun z => z.prop)).subtype_mk _
  have h := ((continuous_chartJet e 0).comp continuous_subtype_val.fst).eval hc
  have h' : Continuous fun z => chartJet e 0 z.val.1 (c z) (0 : Fin 0 → E) := by
    exact (continuous_eval_const _).comp h
  convert h' using 1
  funext z
  simp only [chartJet_apply, iteratedFDerivWithin_zero_apply, Function.comp_apply, c]
  rw [e.val.left_inv z.prop]
  rfl

/-- Evaluation of a smooth scalar function at a variable point is jointly continuous. -/
theorem continuous_eval [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] :
    Continuous (fun z : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × M => z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  let e : Chart E M := ⟨chartAt E z.2, chart_mem_maximalAtlas z.2⟩
  exact (continuousOn_eval_chart e).continuousAt
    ((e.val.open_source.preimage continuous_snd).mem_nhds (mem_chart_source E z.2))

/-- The pointwise-correct forgetful map from smooth functions to continuous functions is
continuous for the smooth and compact-open topologies. -/
theorem continuous_toContinuousMap [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] :
    Continuous (toContinuousMap : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ → C(M, ℝ)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_eval

end SmoothMapTopology
