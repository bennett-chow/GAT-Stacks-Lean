/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapTopology
import RicciFlow.Analysis.Calculus.SmoothCompositionContinuity

/-!
# Atlas independence and fixed smooth pullback

Joint continuity of coordinate derivatives can be checked in any covering
family of smooth charts. This gives continuity of precomposition by a fixed
smooth map for the actual smooth topology on scalar functions.
-/

open Set Topology ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace SmoothMapTopology

variable {E M E' N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace N] [ChartedSpace E' N] [TopologicalSpace P]

private theorem continuous_joint_chartJet_comp_of_cover
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E'), N⟯)
    (f : P → C^∞⟮𝓘(ℝ, E'), N; ℝ⟯)
    (A : Set (Chart E' N)) (hcover : ∀ x : N, ∃ e ∈ A, x ∈ e.val.source)
    (hjet : ∀ e ∈ A, ∀ j, Continuous fun z : P × e.val.target =>
      chartJet e j (f z.1) z.2) (a : Chart E M) (n : ℕ) :
    Continuous fun z : P × a.val.target => chartJet a n ((f z.1).comp g) z.2 := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨b, hbA, hb⟩ := hcover (g (a.val.symm z.2))
  let U : Set E := a.val.target ∩ (g ∘ a.val.symm) ⁻¹' b.val.source
  have hga : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞
      (g ∘ a.val.symm) a.val.target :=
    g.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas a.property)
  have hU : IsOpen U := hga.continuousOn.isOpen_inter_preimage
    a.val.open_target b.val.open_source
  have hzU : (z.2 : E) ∈ U := ⟨z.2.property, hb⟩
  let φ : E → E' := b.val ∘ g ∘ a.val.symm
  have hφ : ContDiffOn ℝ ∞ φ U :=
    ((contMDiffOn_of_mem_maximalAtlas b.property).comp
      (hga.mono inter_subset_left) fun _ hx => hx.2).contDiffOn
  have hφmap : MapsTo φ U b.val.target := fun x hx => b.val.map_source hx.2
  have hc := continuous_iteratedFDerivWithin_comp_right hU b.val.open_target hφ hφmap
    (fun p => contDiffOn_chart b (f p)) (fun j => hjet b hbA j) n
  have heq (p : P) (x : E) (hx : x ∈ U) :
      iteratedFDerivWithin ℝ n ((f p ∘ b.val.symm) ∘ φ) U x =
        chartJet a n ((f p).comp g) ⟨x, hx.1⟩ := by
    have hgerm : (f p ∘ b.val.symm) ∘ φ =ᶠ[𝓝 x]
        ((f p).comp g ∘ a.val.symm) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      change f p (b.val.symm (b.val (g (a.val.symm y)))) = f p (g (a.val.symm y))
      exact congrArg (f p) (b.val.left_inv hy.2)
    rw [iteratedFDerivWithin_of_isOpen n hU hx, chartJet_apply,
      iteratedFDerivWithin_of_isOpen n a.val.open_target hx.1]
    exact (hgerm.iteratedFDeriv ℝ n).eq_of_nhds
  let S : Set (P × a.val.target) := {q | (q.2 : E) ∈ U}
  have hS : IsOpen S := hU.preimage (continuous_subtype_val.comp continuous_snd)
  have hcont : ContinuousOn
      (fun q : P × a.val.target => chartJet a n ((f q.1).comp g) q.2) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous (fun q : S =>
        ((q.val.1, ⟨q.val.2, q.property⟩) : P × U)) :=
      continuous_subtype_val.fst.prodMk
        ((continuous_subtype_val.comp continuous_subtype_val.snd).subtype_mk _)
    exact (hc.comp hmap).congr fun q => heq q.val.1 q.val.2 q.property
  exact hcont.continuousAt (hS.mem_nhds hzU)

/-- Any covering collection of compatible smooth charts detects the smooth
topology through joint continuity of the genuine coordinate derivatives. -/
theorem continuous_iff_joint_chartJet_of_cover [FiniteDimensional ℝ E]
    (f : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (A : Set (Chart E M))
    (hcover : ∀ x : M, ∃ e ∈ A, x ∈ e.val.source) :
    Continuous f ↔ ∀ e ∈ A, ∀ j,
      Continuous fun z : P × e.val.target => chartJet e j (f z.1) z.2 := by
  constructor
  · intro hf e _ j
    exact (continuous_iff_joint_chartJet f).mp hf e j
  · intro hf
    apply (continuous_iff_joint_chartJet f).mpr
    intro e j
    exact continuous_joint_chartJet_comp_of_cover
      (ContMDiffMap.id (I := 𝓘(ℝ, E)) (M := M)) f A hcover hf e j

/-- The smooth topology is the initial topology of the jets in any covering
collection of compatible charts; restricting from the maximal atlas does not change it. -/
theorem topology_eq_iInf_of_cover [FiniteDimensional ℝ E]
    (A : Set (Chart E M)) (hcover : ∀ x : M, ∃ e ∈ A, x ∈ e.val.source) :
    (instTopologicalSpace : TopologicalSpace C^∞⟮𝓘(ℝ, E), M; ℝ⟯) =
      ⨅ (e : Chart E M) (_ : e ∈ A) (j : ℕ),
        TopologicalSpace.induced (chartJet e j) inferInstance := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun e => le_iInf fun _ => le_iInf fun j =>
      iInf_le_of_le e (iInf_le _ j)
  · let tA : TopologicalSpace C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
      ⨅ (e : Chart E M) (_ : e ∈ A) (j : ℕ),
        TopologicalSpace.induced (chartJet e j) inferInstance
    have hid : Continuous[tA, instTopologicalSpace] (id :
        C^∞⟮𝓘(ℝ, E), M; ℝ⟯ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) := by
      let : TopologicalSpace C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := tA
      apply (continuous_iff_joint_chartJet_of_cover id A hcover).mpr
      intro e he j
      let : LocallyCompactSpace e.val.target :=
        e.val.open_target.isOpenEmbedding_subtypeVal.locallyCompactSpace
      have hj : Continuous (chartJet e j) :=
        continuous_iff_le_induced.mpr
          (iInf_le_of_le e (iInf_le_of_le he (iInf_le _ j)))
      exact (hj.comp continuous_fst).eval continuous_snd
    exact continuous_id_iff_le.mp hid

/-- Precomposition by a fixed smooth map is continuous in the smooth topology
on scalar functions. No compactness of either manifold is needed. -/
theorem continuous_precomp [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [IsManifold 𝓘(ℝ, E') ∞ N]
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E'), N⟯) :
    Continuous (fun f : C^∞⟮𝓘(ℝ, E'), N; ℝ⟯ => f.comp g) := by
  apply (continuous_iff_joint_chartJet _).mpr
  intro a n
  apply continuous_joint_chartJet_comp_of_cover g id Set.univ ?_ ?_ a n
  · intro x
    exact ⟨⟨chartAt E' x, chart_mem_maximalAtlas x⟩, Set.mem_univ _, mem_chart_source E' x⟩
  · intro e _ j
    exact (continuous_iff_joint_chartJet id).mp continuous_id e j

/-- The continuous linear pullback of scalar smooth functions by a fixed smooth map. -/
noncomputable def pullbackCLM [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [IsManifold 𝓘(ℝ, E') ∞ N]
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E'), N⟯) :
    C^∞⟮𝓘(ℝ, E'), N; ℝ⟯ →L[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯ where
  toFun f := f.comp g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_precomp g

/-- The smooth pullback has its canonical pointwise composition formula. -/
@[simp]
theorem pullbackCLM_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [IsManifold 𝓘(ℝ, E') ∞ N]
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E'), N⟯)
    (f : C^∞⟮𝓘(ℝ, E'), N; ℝ⟯) (x : M) : pullbackCLM g f x = f (g x) := rfl

end SmoothMapTopology
