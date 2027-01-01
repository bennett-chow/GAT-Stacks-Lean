/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothManifoldMapCoordinates

/-!
# Joint composition of smooth manifold maps

Both maps vary in their actual compact-open smooth topologies. The local
Taylor formula uses the varying outer jets at the varying inner value.
-/

noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace SmoothManifoldMapTopology

variable {E F M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]
  [TopologicalSpace P]

private theorem continuousOn_varying_scalarJet
    (f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)
    (u : P → C^∞⟮𝓘(ℝ, F), N; ℝ⟯)
    (hf : Continuous[_, topology] f) (hu : Continuous u)
    (a : SmoothMapTopology.Chart E M) (b : SmoothMapTopology.Chart F N) (n : ℕ) :
    ContinuousOn (fun q : P × E =>
      iteratedFDeriv ℝ n (u q.1 ∘ f q.1 ∘ a.val.symm) q.2)
      (coordinateDomain a b f) := by
  let D := coordinateDomain a b f
  have hin (j : ℕ) : Continuous (fun q : D =>
      ftaylorSeries ℝ (b.val ∘ f q.val.1 ∘ a.val.symm) q.val.2 j) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_coordinateJet f hf a b j)
  have hvalue : Continuous (fun q : D => b.val (f q.val.1 (a.val.symm q.val.2))) := by
    simpa only [ftaylorSeries, iteratedFDeriv_zero_apply, Function.comp_def] using
      (continuous_eval_const (0 : Fin 0 → E)).comp (hin 0)
  let v : D → P × b.val.target := fun q =>
    (q.val.1, ⟨b.val (f q.val.1 (a.val.symm q.val.2)), b.val.map_source q.property.2⟩)
  have hv : Continuous v := continuous_subtype_val.fst.prodMk (hvalue.subtype_mk _)
  have hout (j : ℕ) : Continuous (fun q : D =>
      ftaylorSeries ℝ (u q.val.1 ∘ b.val.symm)
        (b.val (f q.val.1 (a.val.symm q.val.2))) j) := by
    have hc := ((SmoothMapTopology.continuous_iff_joint_chartJet u).mp hu b j).comp hv
    apply hc.congr
    intro q
    exact iteratedFDerivWithin_of_isOpen j b.val.open_target (v q).2.property
  rw [continuousOn_iff_continuous_domRestrict]
  apply (FormalMultilinearSeries.continuous_taylorComp _ _ hin hout n).congr
  intro q
  let U : Set E := a.val.target ∩ (f q.val.1 ∘ a.val.symm) ⁻¹' b.val.source
  have hU : IsOpen U :=
    ((f q.val.1).contMDiff.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas a.property)).continuousOn.isOpen_inter_preimage
        a.val.open_target b.val.open_source
  have hqU : q.val.2 ∈ U := q.property
  have hcomp := iteratedFDeriv_comp (f := b.val ∘ f q.val.1 ∘ a.val.symm)
    (g := u q.val.1 ∘ b.val.symm) (x := q.val.2)
    ((SmoothMapTopology.contDiffOn_chart b (u q.val.1)).contDiffAt
      (b.val.open_target.mem_nhds (b.val.map_source q.property.2)))
    ((contDiffOn_coordinates a b (f q.val.1)).contDiffAt (hU.mem_nhds hqU)) (i := n)
    (by simp)
  have hg : ((u q.val.1 ∘ b.val.symm) ∘ (b.val ∘ f q.val.1 ∘ a.val.symm))
      =ᶠ[𝓝 q.val.2] (u q.val.1 ∘ f q.val.1 ∘ a.val.symm) := by
    filter_upwards [hU.mem_nhds hqU] with z hz
    exact congrArg (u q.val.1) (b.val.left_inv hz.2)
  exact hcomp.symm.trans ((hg.iteratedFDeriv ℝ n).eq_of_nhds)

end SmoothManifoldMapTopology

namespace SmoothMapTopology

variable {E F M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]
  [TopologicalSpace P]

/-- Variable scalar precomposition preserves arbitrary continuous parameter families. -/
theorem continuous_precomp_of_continuous
    (f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)
    (u : P → C^∞⟮𝓘(ℝ, F), N; ℝ⟯)
    (hf : Continuous[_, SmoothManifoldMapTopology.topology] f) (hu : Continuous u) :
    Continuous (fun p => (u p).comp (f p)) := by
  have heval : Continuous (fun q : P × M => f q.1 q.2) := by
    let := SmoothManifoldMapTopology.topology (E := E) (M := M) (F := F) (N := N)
    exact SmoothManifoldMapTopology.continuous_eval.comp
      ((hf.comp continuous_fst).prodMk continuous_snd)
  apply (continuous_iff_joint_chartJet _).mpr
  intro a n
  rw [continuous_iff_continuousAt]
  intro q
  let b : Chart F N := ⟨chartAt F (f q.1 (a.val.symm q.2)), chart_mem_maximalAtlas _⟩
  let S : Set (P × a.val.target) :=
    {r | (r.1, (r.2 : E)) ∈ SmoothManifoldMapTopology.coordinateDomain a b f}
  have hS : IsOpen S :=
    (SmoothManifoldMapTopology.isOpen_coordinateDomain a b f heval).preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hqS : q ∈ S := ⟨q.2.property, mem_chart_source F _⟩
  have hc := continuousOn_iff_continuous_domRestrict.mp
    (SmoothManifoldMapTopology.continuousOn_varying_scalarJet f u hf hu a b n)
  have hr : Continuous (fun r : S =>
      (⟨(r.val.1, (r.val.2 : E)), r.property⟩ :
        SmoothManifoldMapTopology.coordinateDomain a b f)) :=
    (continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.comp continuous_subtype_val.snd)).subtype_mk _
  have hg : ContinuousOn
      (fun r : P × a.val.target => chartJet a n ((u r.1).comp (f r.1)) r.2) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (hc.comp hr).congr
    intro r
    exact (iteratedFDerivWithin_of_isOpen n a.val.open_target r.val.2.property).symm
  exact hg.continuousAt (hS.mem_nhds hqS)

/-- Joint precomposition of an actual scalar function by an actual smooth map. -/
theorem continuous_precomp_joint :
    let := SmoothManifoldMapTopology.topology (E := E) (M := M) (F := F) (N := N)
    Continuous (fun q : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ × C^∞⟮𝓘(ℝ, F), N; ℝ⟯ =>
      q.2.comp q.1) := by
  let := SmoothManifoldMapTopology.topology (E := E) (M := M) (F := F) (N := N)
  exact continuous_precomp_of_continuous Prod.fst Prod.snd continuous_fst continuous_snd

/-- Variable scalar precomposition preserves convergence along every filter. -/
theorem tendsto_precomp {ι : Type*} {l : Filter ι}
    {f : ι → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯}
    {f₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯}
    {u : ι → C^∞⟮𝓘(ℝ, F), N; ℝ⟯} {u₀ : C^∞⟮𝓘(ℝ, F), N; ℝ⟯}
    (hf : Tendsto f l (@nhds _ SmoothManifoldMapTopology.topology f₀))
    (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun i => (u i).comp (f i)) l (𝓝 (u₀.comp f₀)) := by
  let := SmoothManifoldMapTopology.topology (E := E) (M := M) (F := F) (N := N)
  exact continuous_precomp_joint.continuousAt.tendsto.comp (hf.prodMk_nhds hu)

end SmoothMapTopology

namespace SmoothManifoldMapTopology

variable {E F G M N Q P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]
  [TopologicalSpace Q] [ChartedSpace G Q]
  [TopologicalSpace P]

/-- Jointly varying actual smooth maps compose continuously for arbitrary parameters. -/
theorem continuous_comp_of_continuous
    (g : P → C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, G), Q⟯)
    (f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)
    (hg : Continuous[_, topology] g) (hf : Continuous[_, topology] f) :
    Continuous[_, topology] (fun p => (g p).comp (f p)) := by
  apply (continuous_iff_probes _).mpr
  intro u
  exact SmoothMapTopology.continuous_precomp_of_continuous f
    (fun p => u.comp (g p)) hf ((continuous_iff_probes g).mp hg u)

/-- Actual composition is jointly continuous in the two compact-open smooth topologies. -/
theorem continuous_comp :
    let := topology (E := F) (M := N) (F := G) (N := Q)
    let := topology (E := E) (M := M) (F := F) (N := N)
    Continuous[_, topology]
      (fun q : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, G), Q⟯ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ =>
        q.1.comp q.2) := by
  let := topology (E := F) (M := N) (F := G) (N := Q)
  let := topology (E := E) (M := M) (F := F) (N := N)
  exact continuous_comp_of_continuous Prod.fst Prod.snd continuous_fst continuous_snd

/-- Composition preserves simultaneous convergence along an arbitrary filter. -/
theorem tendsto_comp {ι : Type*} {l : Filter ι}
    {g : ι → C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, G), Q⟯}
    {g₀ : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, G), Q⟯}
    {f : ι → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯}
    {f₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯}
    (hg : Tendsto g l (@nhds _ topology g₀))
    (hf : Tendsto f l (@nhds _ topology f₀)) :
    Tendsto (fun i => (g i).comp (f i)) l (@nhds _ topology (g₀.comp f₀)) := by
  let := topology (E := F) (M := N) (F := G) (N := Q)
  let := topology (E := E) (M := M) (F := F) (N := N)
  let := topology (E := E) (M := M) (F := G) (N := Q)
  exact continuous_comp.continuousAt.tendsto.comp (hg.prodMk_nhds hf)

/-- Fixed smooth precomposition is a specialization of genuine joint composition. -/
theorem continuous_precomp (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) :
    Continuous[topology, topology]
      (fun g : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, G), Q⟯ => g.comp f) := by
  let := topology (E := F) (M := N) (F := G) (N := Q)
  let := topology (E := E) (M := M) (F := F) (N := N)
  exact continuous_comp_of_continuous id (fun _ => f) continuous_id _root_.continuous_const

end SmoothManifoldMapTopology
