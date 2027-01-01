/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Analysis.Calculus.Compactness.QuadrantLocalExtension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Genuine joint kernel extensions at the original outer time faces -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Full joint within-smoothness on the positive-gap domain supplies actual
local extensions across either outer time face, including their intersection.
The extension asserts no equation or metric beyond the original slab. -/
theorem kernelSmoothOn_of_contMDiffOn {K : KernelFunction M} {a b : ℝ}
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b)) : KernelSmoothOn (I := I) K a b := by
  intro p hp
  let Q : Set (ℝ × (ℝ × (E × E))) := Ici 0 ×ˢ (Ici 0 ×ˢ univ)
  let U : Set (ℝ × (ℝ × (E × E))) :=
    {q | a + q.2.1 < b - q.1 ∧ q.2.2.1 ∈ (extChartAt I p.1.2).target ∧
      q.2.2.2 ∈ (extChartAt I p.2.2).target}
  let P : (ℝ × (ℝ × (E × E))) → (ℝ × M) × (ℝ × M) := fun q =>
    ((b - q.1, (extChartAt I p.1.2).symm q.2.2.1),
      (a + q.2.1, (extChartAt I p.2.2).symm q.2.2.2))
  let X : ((ℝ × M) × (ℝ × M)) → ℝ × (ℝ × (E × E)) := fun q =>
    (b - q.1.1, (q.2.1 - a, (extChartAt I p.1.2 q.1.2, extChartAt I p.2.2 q.2.2)))
  let V : Set ((ℝ × M) × (ℝ × M)) :=
    {q | q.1.2 ∈ (extChartAt I p.1.2).source ∧ q.2.2 ∈ (extChartAt I p.2.2).source}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_const.add continuous_snd.fst)
      (continuous_const.sub continuous_fst)).inter
      (((isOpen_extChartAt_target p.1.2).preimage continuous_snd.snd.fst).inter
        ((isOpen_extChartAt_target p.2.2).preimage continuous_snd.snd.snd))
  have hV : IsOpen V :=
    ((isOpen_extChartAt_source p.1.2).preimage continuous_fst.snd).inter
      ((isOpen_extChartAt_source p.2.2).preimage continuous_snd.snd)
  have hpV : p ∈ V := ⟨mem_extChartAt_source _, mem_extChartAt_source _⟩
  have hx : ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × (E × E))) 𝓘(ℝ, E) ∞
      (fun q => q.2.2.1) (Q ∩ U) := contDiff_snd.snd.fst.contMDiff.contMDiffOn
  have hy : ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × (E × E))) 𝓘(ℝ, E) ∞
      (fun q => q.2.2.2) (Q ∩ U) := contDiff_snd.snd.snd.contMDiff.contMDiffOn
  have ht : ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × (E × E))) 𝓘(ℝ, ℝ) ∞
      (fun q => b - q.1) (Q ∩ U) :=
    (contDiff_const.sub contDiff_fst).contMDiff.contMDiffOn
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × (E × E))) 𝓘(ℝ, ℝ) ∞
      (fun q => a + q.2.1) (Q ∩ U) :=
    (contDiff_const.add contDiff_snd.fst).contMDiff.contMDiffOn
  have hP : ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × (E × E)))
      ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞ P (Q ∩ U) :=
    (ht.prodMk ((contMDiffOn_extChartAt_symm p.1.2).comp hx
      (fun q hq => hq.2.2.1))).prodMk
      (hs.prodMk ((contMDiffOn_extChartAt_symm p.2.2).comp hy
        (fun q hq => hq.2.2.2)))
  have hmaps : MapsTo P (Q ∩ U) (kernelDomain M a b) := by
    intro q hq
    exact ⟨by exact le_add_of_nonneg_right hq.1.2.1, hq.2.1,
      by exact sub_le_self _ hq.1.1⟩
  have hf : ContDiffOn ℝ ∞ (kernelUncurry K ∘ P) (Q ∩ U) :=
    (hK.comp hP hmaps).contDiffOn
  have hpU : X p ∈ U := by
    refine ⟨?_, (extChartAt I p.1.2).map_source hpV.1,
      (extChartAt I p.2.2).map_source hpV.2⟩
    dsimp [X]
    linarith [hp.2.1]
  obtain ⟨G, hG, hGeq⟩ :=
    RicciFlow.Analysis.Calculus.exists_contDiff_extension_quadrant_nhdsWithin hf hU hpU
  have hX : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      𝓘(ℝ, ℝ × (ℝ × (E × E))) ∞ X V :=
    (contMDiffOn_const.sub (contMDiff_fst.fst).contMDiffOn).prodMk_space
      (((contMDiff_snd.fst).contMDiffOn.sub contMDiffOn_const).prodMk_space
        (((contMDiffOn_extChartAt (I := I) (x := p.1.2)).comp (contMDiff_fst.snd).contMDiffOn
          (fun q hq => by simpa only [Set.mem_preimage, extChartAt_source] using hq.1)).prodMk_space
          ((contMDiffOn_extChartAt (I := I) (x := p.2.2)).comp (contMDiff_snd.snd).contMDiffOn
            (fun q hq => by simpa only [Set.mem_preimage, extChartAt_source] using hq.2))))
  have hXP : ContinuousAt X p := (hX p hpV).continuousWithinAt.continuousAt (hV.mem_nhds hpV)
  have hXmaps : MapsTo X (kernelDomain M a b) Q := by
    intro q hq
    exact ⟨sub_nonneg.mpr hq.2.2, sub_nonneg.mpr hq.1, mem_univ _⟩
  have hlim : Tendsto X (𝓝[kernelDomain M a b] p) (𝓝[Q] X p) :=
    hXP.continuousWithinAt.tendsto_nhdsWithin hXmaps
  have heq : (G ∘ X) =ᶠ[𝓝[kernelDomain M a b] p] kernelUncurry K := by
    filter_upwards [hlim hGeq, nhdsWithin_le_nhds (hV.mem_nhds hpV)] with q hq hqV
    change G (X q) = kernelUncurry K q
    rw [hq]
    dsimp only [Function.comp_def, P, X]
    rw [(extChartAt I p.1.2).left_inv hqV.1, (extChartAt I p.2.2).left_inv hqV.2]
    simp only [sub_sub_cancel, add_sub_cancel]
  obtain ⟨W, hW, hWeq⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp heq
  refine ⟨W ∩ V, inter_mem hW (hV.mem_nhds hpV), G ∘ X,
    hG.contMDiff.comp_contMDiffOn (hX.mono inter_subset_right), ?_⟩
  intro q hq
  exact hWeq ⟨hq.1.1, hq.2⟩

end RicciFlow.Analysis.Heat.Evolving
