/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.RadialIntegralSmoothness
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Smooth vector-valued radial integration with manifold parameters -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry.Integral
namespace RicciFlow.Analysis.Integration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

/-- Actual vector-valued radial integration preserves joint smoothness in
manifold parameters and the original normal vector variable. -/
theorem contMDiffOn_radialIntegral_joint
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    {A : Set P} (hA : IsOpen A) {f : P → E → G}
    (hf : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, G) ∞
      (Function.uncurry f) (A ×ˢ U))
 :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, G) ∞
      (fun z : P × E => radialIntegral k (f z.1) z.2) (A ×ˢ U) := by
  intro z hz
  let c := extChartAt IP z.1
  let V : Set EP := c.target ∩ c.symm ⁻¹' A
  have hV : IsOpen V :=
    (contMDiffOn_extChartAt_symm (n := ∞) z.1).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target z.1) hA
  have hmap : ContMDiffOn (𝓘(ℝ, EP).prod 𝓘(ℝ, E)) (IP.prod 𝓘(ℝ, E)) ∞
      (fun q : EP × E => (c.symm q.1, q.2)) (V ×ˢ U) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) z.1).comp contMDiffOn_fst
      (fun _ hq => hq.1.1)).prodMk contMDiffOn_snd
  have hf' : ContDiffOn ℝ ∞
      (Function.uncurry (fun p : EP => f (c.symm p))) (V ×ˢ U) :=
    by
    have h := hf.comp hmap (fun _ hq => ⟨hq.1.2, hq.2⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffOn
  have hout := DifferentialGeometry.Integral.contDiffOn_radialIntegral_joint
    (⊤ : ℕ∞) k hV hU hstar hf'
  have hz' : (c z.1, z.2) ∈ V ×ˢ U := by
    refine ⟨⟨c.map_source (mem_extChartAt_source z.1), ?_⟩, hz.2⟩
    change c.symm (c z.1) ∈ A
    rw [c.left_inv (mem_extChartAt_source z.1)]
    exact hz.1
  have hc : ContMDiffAt (IP.prod 𝓘(ℝ, E)) (𝓘(ℝ, EP).prod 𝓘(ℝ, E)) ∞
      (fun p : P × E => (c p.1, p.2)) z :=
    (contMDiffAt_extChartAt.comp z contMDiffAt_fst).prodMk contMDiffAt_snd
  have hd := (hout.contDiffAt ((hV.prod hU).mem_nhds hz')).contMDiffAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hd
  have hh := hd.comp z hc
  apply (hh.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [continuousAt_fst.eventually (extChartAt_source_mem_nhds (I := IP) z.1)]
    with p hp
  simp only [Function.comp_apply, c.left_inv hp]

end RicciFlow.Analysis.Integration
