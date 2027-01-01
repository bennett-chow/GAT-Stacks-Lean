/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothManifoldMapTopology
import RicciFlow.Geometry.Manifold.SmoothMapPullback
import RicciFlow.Analysis.Calculus.SmoothCompositionContinuity

/-!
# Genuine local coordinate jets of manifold-valued smooth maps

Scalar probes recover actual vector coordinate jets locally, and the finite
Taylor composition formula gives the converse for arbitrary parameter spaces.
-/

noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
namespace SmoothManifoldMapTopology

variable {E F M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] [TopologicalSpace P]

/-- The actual common domain of two coordinate charts for a family. -/
def coordinateDomain (a : SmoothMapTopology.Chart E M) (b : SmoothMapTopology.Chart F N)
    (f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) : Set (P × E) :=
  {q | q.2 ∈ a.val.target ∧ f q.1 (a.val.symm q.2) ∈ b.val.source}

/-- Ordinary spatial derivatives of the actual coordinate expression. Statements
about this map restrict to `coordinateDomain`, where the expression is smooth. -/
def coordinateJet (a : SmoothMapTopology.Chart E M) (b : SmoothMapTopology.Chart F N)
    (j : ℕ) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) (z : E) : E [×j]→L[ℝ] F :=
  iteratedFDeriv ℝ j (b.val ∘ f ∘ a.val.symm) z

/-- Joint evaluation makes the common coordinate domain open. -/
theorem isOpen_coordinateDomain
    (a : SmoothMapTopology.Chart E M) (b : SmoothMapTopology.Chart F N)
    (f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)
    (hf : Continuous (fun q : P × M => f q.1 q.2)) :
    IsOpen (coordinateDomain a b f) := by
  have h : ContinuousOn (fun q : P × E => f q.1 (a.val.symm q.2))
      (Prod.snd ⁻¹' a.val.target) :=
    hf.comp_continuousOn (continuous_fst.continuousOn.prodMk
      (a.val.symm.continuousOn.comp continuous_snd.continuousOn fun _ h => h))
  exact h.isOpen_inter_preimage (a.val.open_target.preimage continuous_snd) b.val.open_source

/-- Each coordinate expression is actually smooth on its displayed open fiber. -/
theorem contDiffOn_coordinates (a : SmoothMapTopology.Chart E M)
    (b : SmoothMapTopology.Chart F N) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) :
    ContDiffOn ℝ ∞ (b.val ∘ f ∘ a.val.symm)
      (a.val.target ∩ (f ∘ a.val.symm) ⁻¹' b.val.source) :=
  ((contMDiffOn_of_mem_maximalAtlas b.property).comp
    ((f.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas a.property)).mono
      inter_subset_left) (fun _ hx => hx.2)).contDiffOn

private theorem continuous_multilinear_of_projections
    {G Q : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [TopologicalSpace Q] {j : ℕ}
    (T : Q → E [×j]→L[ℝ] G)
    (h : ∀ ℓ : G →L[ℝ] ℝ, Continuous (fun q => ℓ.compContinuousMultilinearMap (T q))) :
    Continuous T := by
  let b := Module.finBasis ℝ G
  let ℓ (i : Fin (Module.finrank ℝ G)) : G →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  have hp := (ContinuousMultilinearMap.piₗᵢ ℝ (fun _ : Fin j => E)).continuous.comp
    (continuous_pi fun i => h (ℓ i))
  have hc := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin j => E) (Fin (Module.finrank ℝ G) → ℝ) G)
      b.equivFunL.symm.toContinuousLinearMap).continuous.comp hp
  apply hc.congr
  intro q
  ext v
  exact b.equivFunL.symm_apply_apply (T q v)

private theorem global_smooth_coordinate_extension [FiniteDimensional ℝ F]
    [T2Space N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (b : SmoothMapTopology.Chart F N) {y : N} (hy : y ∈ b.val.source) :
    ∃ κ : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, F), F⟯,
      (κ : N → F) =ᶠ[𝓝 y] b.val := by
  obtain ⟨β, _, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, F)) y).mem_iff.mp
    (b.val.open_source.mem_nhds hy)
  have hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (fun z => β z • b.val z) := by
    apply contMDiff_of_tsupport
    intro z hz
    have hz' := hβ (tsupport_smul_subset_left _ _ hz)
    exact β.contMDiffAt.smul
      ((contMDiffOn_of_mem_maximalAtlas b.property z hz').contMDiffAt
        (b.val.open_source.mem_nhds hz'))
  refine ⟨⟨fun z => β z • b.val z, hs⟩, ?_⟩
  filter_upwards [β.eventuallyEq_one] with z hz
  change β z • b.val z = _
  change β z = 1 at hz
  rw [hz, one_smul]

private theorem continuous_vectorJet_of_probes [FiniteDimensional ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)
    (hf : Continuous[_, topology] f)
    (κ : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, G), G⟯)
    (a : SmoothMapTopology.Chart E M) (j : ℕ) :
    Continuous (fun q : P × a.val.target =>
      iteratedFDeriv ℝ j (κ ∘ f q.1 ∘ a.val.symm) q.2) := by
  apply continuous_multilinear_of_projections
  intro ℓ
  let u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯ := ⟨ℓ ∘ κ, ℓ.contMDiff.comp κ.contMDiff⟩
  have hu := (continuous_iff_probes f).mp hf u
  have hc := (SmoothMapTopology.continuous_iff_joint_chartJet _).mp hu a j
  apply hc.congr
  intro q
  rw [SmoothMapTopology.chartJet_apply,
    iteratedFDerivWithin_of_isOpen j a.val.open_target q.2.property]
  exact ℓ.iteratedFDeriv_comp_left
    (((κ.contMDiff.comp (f q.1).contMDiff).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas a.property)).contDiffOn.contDiffAt
      (a.val.open_target.mem_nhds q.2.property)) (by simp)

private theorem continuous_coordinate_evaluation
    (a : SmoothMapTopology.Chart E M) (b : SmoothMapTopology.Chart F N)
    (f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)
    (hf : Continuous (fun q : P × M => f q.1 q.2)) :
    Continuous (fun q : coordinateDomain a b f => f q.val.1 (a.val.symm q.val.2)) := by
  exact hf.comp (continuous_subtype_val.fst.prodMk
    (a.val.symm.continuousOn.comp_continuous continuous_subtype_val.snd
      (fun q => q.property.1)))

/-- Every genuine joint coordinate jet is continuous for the smooth topology. -/
theorem continuousOn_coordinateJet [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)
    (hf : Continuous[_, topology] f)
    (a : SmoothMapTopology.Chart E M) (b : SmoothMapTopology.Chart F N) (j : ℕ) :
    ContinuousOn (fun q => coordinateJet a b j (f q.1) q.2) (coordinateDomain a b f) := by
  have heval : Continuous (fun q : P × M => f q.1 q.2) := by
    let := topology (E := E) (M := M) (F := F) (N := N)
    exact continuous_eval.comp ((hf.comp continuous_fst).prodMk continuous_snd)
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro q
  obtain ⟨κ, hκ⟩ := global_smooth_coordinate_extension b q.property.2
  obtain ⟨V, hVeq, hV, hqV⟩ := mem_nhds_iff.mp hκ
  have hc := (continuous_vectorJet_of_probes f hf κ a j).comp
    (continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.snd.subtype_mk
        (fun q : coordinateDomain a b f => q.property.1)))
  apply hc.continuousAt.congr_of_eventuallyEq
  have hev := (continuous_coordinate_evaluation a b f heval).continuousAt.eventually
    (hV.mem_nhds hqV)
  filter_upwards [hev] with r hr
  have hg : (κ ∘ f r.val.1 ∘ a.val.symm) =ᶠ[𝓝 r.val.2]
      (b.val ∘ f r.val.1 ∘ a.val.symm) := by
    have hs := (f r.val.1).contMDiff.continuous.continuousAt.comp
      (a.val.symm.continuousOn.continuousAt (a.val.open_target.mem_nhds r.property.1))
    have heq : EqOn (κ : N → F) b.val V := fun z hz => hVeq hz
    exact (heq.eventuallyEq_of_mem (hV.mem_nhds hr)).comp_tendsto hs
  exact (hg.iteratedFDeriv ℝ j).eq_of_nhds.symm

private theorem continuousOn_probe_coordinateJet
    (f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)
    (a : SmoothMapTopology.Chart E M) (b : SmoothMapTopology.Chart F N)
    (hjet : ∀ j, ContinuousOn (fun q => coordinateJet a b j (f q.1) q.2)
      (coordinateDomain a b f)) (u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯) (n : ℕ) :
    ContinuousOn (fun q : P × E => iteratedFDeriv ℝ n (u ∘ f q.1 ∘ a.val.symm) q.2)
      (coordinateDomain a b f) := by
  let D := coordinateDomain a b f
  have hin (j : ℕ) : Continuous (fun q : D =>
      ftaylorSeries ℝ (b.val ∘ f q.val.1 ∘ a.val.symm) q.val.2 j) :=
    continuousOn_iff_continuous_domRestrict.mp (hjet j)
  have hvalue : Continuous (fun q : D => b.val (f q.val.1 (a.val.symm q.val.2))) := by
    simpa only [ftaylorSeries, iteratedFDeriv_zero_apply, Function.comp_def] using
      (continuous_eval_const (0 : Fin 0 → E)).comp (hin 0)
  let v : D → b.val.target := fun q => ⟨b.val (f q.val.1 (a.val.symm q.val.2)),
    b.val.map_source q.property.2⟩
  have hv : Continuous v := hvalue.subtype_mk _
  have hout (j : ℕ) : Continuous (fun q : D =>
      ftaylorSeries ℝ (u ∘ b.val.symm) (b.val (f q.val.1 (a.val.symm q.val.2))) j) := by
    have hc := (SmoothMapTopology.chartJet b j u).continuous.comp hv
    apply hc.congr
    intro q
    exact iteratedFDerivWithin_of_isOpen j b.val.open_target (v q).property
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
    (g := u ∘ b.val.symm) (x := q.val.2)
    ((SmoothMapTopology.contDiffOn_chart b u).contDiffAt
      (b.val.open_target.mem_nhds (b.val.map_source q.property.2)))
    ((contDiffOn_coordinates a b (f q.val.1)).contDiffAt (hU.mem_nhds hqU)) (i := n)
    (by simp)
  have hg : ((u ∘ b.val.symm) ∘ (b.val ∘ f q.val.1 ∘ a.val.symm)) =ᶠ[𝓝 q.val.2]
      (u ∘ f q.val.1 ∘ a.val.symm) := by
    filter_upwards [hU.mem_nhds hqU] with z hz
    exact congrArg u (b.val.left_inv hz.2)
  exact hcomp.symm.trans ((hg.iteratedFDeriv ℝ n).eq_of_nhds)

/-- The genuine local all-order chart criterion, in any covering smooth atlases.
The parameter space is arbitrary, and the coordinate domains retain image containment. -/
theorem continuous_iff_coordinateJet_of_cover
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)
    (A : Set (SmoothMapTopology.Chart E M))
    (hA : ∀ x : M, ∃ a ∈ A, x ∈ a.val.source)
    (B : Set (SmoothMapTopology.Chart F N))
    (hB : ∀ y : N, ∃ b ∈ B, y ∈ b.val.source) :
    Continuous[_, topology] f ↔
      Continuous (fun q : P × M => f q.1 q.2) ∧
        ∀ a ∈ A, ∀ b ∈ B, ∀ j,
          ContinuousOn (fun q => coordinateJet a b j (f q.1) q.2)
            (coordinateDomain a b f) := by
  constructor
  · intro hf
    refine ⟨?_, fun a _ b _ j => continuousOn_coordinateJet f hf a b j⟩
    let := topology (E := E) (M := M) (F := F) (N := N)
    exact continuous_eval.comp ((hf.comp continuous_fst).prodMk continuous_snd)
  · rintro ⟨heval, hjet⟩
    apply (continuous_iff_probes f).mpr
    intro u
    apply (SmoothMapTopology.continuous_iff_joint_chartJet_of_cover _ A hA).mpr
    intro a ha n
    rw [continuous_iff_continuousAt]
    intro q
    obtain ⟨b, hb, hqb⟩ := hB (f q.1 (a.val.symm q.2))
    let S : Set (P × a.val.target) := {r | (r.1, (r.2 : E)) ∈ coordinateDomain a b f}
    have hS : IsOpen S := (isOpen_coordinateDomain a b f heval).preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hqS : q ∈ S := ⟨q.2.property, hqb⟩
    have hc := continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_probe_coordinateJet f a b (hjet a ha b hb) u n)
    have hr : Continuous (fun r : S =>
        (⟨(r.val.1, (r.val.2 : E)), r.property⟩ : coordinateDomain a b f)) :=
      (continuous_subtype_val.fst.prodMk
        (continuous_subtype_val.comp continuous_subtype_val.snd)).subtype_mk _
    have hg : ContinuousOn
        (fun r : P × a.val.target => SmoothMapTopology.chartJet a n (u.comp (f r.1)) r.2)
        S := by
      rw [continuousOn_iff_continuous_domRestrict]
      apply (hc.comp hr).congr
      intro r
      exact (iteratedFDerivWithin_of_isOpen n a.val.open_target r.val.2.property).symm
    exact hg.continuousAt (hS.mem_nhds hqS)

/-- Maximal-atlas form of the classical local all-order coordinate criterion. -/
theorem continuous_iff_coordinateJet
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f : P → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) :
    Continuous[_, topology] f ↔
      Continuous (fun q : P × M => f q.1 q.2) ∧
        ∀ a : SmoothMapTopology.Chart E M, ∀ b : SmoothMapTopology.Chart F N, ∀ j,
          ContinuousOn (fun q => coordinateJet a b j (f q.1) q.2)
            (coordinateDomain a b f) := by
  simpa only [mem_univ, forall_const] using
    continuous_iff_coordinateJet_of_cover f univ
      (fun x => ⟨⟨chartAt E x, chart_mem_maximalAtlas x⟩, mem_univ _, mem_chart_source E x⟩)
      univ
      (fun y => ⟨⟨chartAt F y, chart_mem_maximalAtlas y⟩, mem_univ _, mem_chart_source F y⟩)

end SmoothManifoldMapTopology
