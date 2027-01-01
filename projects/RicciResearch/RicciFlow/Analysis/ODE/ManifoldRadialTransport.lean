/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.RadialTransport
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Radial transport with genuine manifold parameters

Charts are used only in the parameter. The actual fiber derivative and radial
integral remain unchanged, on the same original open star-convex fiber domain.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace RadialTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

private theorem smooth_family_operation
    (T : (E → ℝ) → (E → ℝ) → E → ℝ) {U : Set E} (hU : IsOpen U)
    (hT : ∀ {V : Set EP}, IsOpen V → ∀ {B F : EP → E → ℝ},
      ContDiffOn ℝ ∞ (Function.uncurry B) (V ×ˢ U) →
      ContDiffOn ℝ ∞ (Function.uncurry F) (V ×ˢ U) →
      ContDiffOn ℝ ∞ (fun z : EP × E => T (B z.1) (F z.1) z.2) (V ×ˢ U))
    {A : Set P} (hA : IsOpen A) {B F : P → E → ℝ}
    (hB : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry B) (A ×ˢ U))
    (hF : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry F) (A ×ˢ U)) :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : P × E => T (B z.1) (F z.1) z.2) (A ×ˢ U) := by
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
  have hB' : ContDiffOn ℝ ∞
      (Function.uncurry (fun p : EP => B (c.symm p))) (V ×ˢ U) :=
    by
    have h := hB.comp hmap (fun _ hq => ⟨hq.1.2, hq.2⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffOn
  have hF' : ContDiffOn ℝ ∞
      (Function.uncurry (fun p : EP => F (c.symm p))) (V ×ˢ U) :=
    by
    have h := hF.comp hmap (fun _ hq => ⟨hq.1.2, hq.2⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffOn
  have hout := hT hV hB' hF'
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

/-- The actual normalized radial factor is smooth in manifold parameters and fiber. -/
theorem contMDiffOn_integratingFactor_joint
    {A : Set P} {U : Set E} (hA : IsOpen A) (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) {B : P → E → ℝ}
    (hB : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry B) (A ×ˢ U)) :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : P × E => integratingFactor (B z.1) z.2) (A ×ˢ U) := by
  exact smooth_family_operation (fun B _ => integratingFactor B) hU
    (by
      intro V hV B F hB' _
      exact contDiffOn_integratingFactor_joint hV hU hstar hB') hA hB hB

/-- The actual inhomogeneous radial integral is smooth in manifold parameters and fiber. -/
theorem contMDiffOn_solution_joint (k : ℕ)
    {A : Set P} {U : Set E} (hA : IsOpen A) (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) {B F : P → E → ℝ}
    (hB : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry B) (A ×ˢ U))
    (hF : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry F) (A ×ˢ U)) :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : P × E => solution k (B z.1) (F z.1) z.2) (A ×ˢ U) := by
  exact smooth_family_operation (solution k) hU
    (by
      intro V hV B F hB' hF'
      exact contDiffOn_solution_joint hV hU hstar hB' k hF') hA hB hF

end RadialTransport
