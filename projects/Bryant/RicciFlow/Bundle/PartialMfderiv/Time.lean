/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Bundle.PartialMfderiv.Interior
import DifferentialGeometry.Bundle.PartialMfderiv.Basic

/-!
# A local time derivative of a manifold directional derivative

A jointly C² scalar function on an open time slab has commuting time and
spatial derivatives at every interior manifold point. No differentiability
outside the given time domain is required. The proof localizes the pinned
foundation's pointwise mixed-derivative theorem by eventual equality.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Commute time and spatial differentiation on an open time slab. -/
theorem hasDerivAt_mvfderiv_time_of_contMDiffOn
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    {F : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => F p.1 p.2) (U ×ˢ univ))
    {x : M} (hx : I.IsInteriorPoint x) (v : TangentSpace I x) :
    HasDerivAt (fun s => mvfderiv (I := I) (F s) x v)
      (mvfderiv (I := I) (fun y => deriv (fun s => F s y) t) x v) t := by
  classical
  have hFat (s : ℝ) (hs : s ∈ U) (y : M) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => F p.1 p.2) (s, y) :=
    hF.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hs, mem_univ y⟩)
  have htime (y : M) : HasDerivAt (fun s => F s y)
      (deriv (fun s => F s y) t) t := by
    have h := (hFat t ht y).comp t (contMDiffAt_id.prodMk contMDiffAt_const)
    have hc : ContDiffAt ℝ 2 (fun s => F s y) t :=
      contMDiffAt_iff_contDiffAt.mp h
    exact (hc.differentiableAt (by norm_num)).hasDerivAt
  have hft : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => deriv (fun s => F s y) t) x := by
    have h := timeDeriv_smoothAt (m := 1) (hFat t ht x) (by norm_num)
    exact (h.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by norm_num)
  let G : ℝ → M → ℝ := fun s y => if s ∈ U then F s y else 0
  have hGF : (fun p : ℝ × M => G p.1 p.2) =ᶠ[𝓝 (t, x)]
      (fun p : ℝ × M => F p.1 p.2) := by
    filter_upwards [continuous_fst.continuousAt (hU.mem_nhds ht)] with p hp
    change p.1 ∈ U at hp
    simp only [G, ite_eq_left hp]
  have hGdiff (s : ℝ) : MDifferentiableAt I 𝓘(ℝ, ℝ) (G s) x := by
    by_cases hs : s ∈ U
    · simpa only [G, ite_eq_left hs, Function.comp_def] using
        ((hFat s hs x).comp x
          (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by norm_num)
    · simpa only [G, ite_eq_right hs] using
        (mdifferentiableAt_const : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun _ : M => (0 : ℝ)) x)
  have hGtime (y : M) : HasDerivAt (fun s => G s y)
      (deriv (fun s => F s y) t) t := by
    apply (htime y).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds ht] with s hs
    simp only [G, ite_eq_left hs]
  have h := hasDerivAt_mvfderiv_of_contMDiffAt hx
    ((hFat t ht x).congr_of_eventuallyEq hGF) hGdiff hft hGtime v
  apply h.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds ht] with s hs
  simp only [G, ite_eq_left hs]

end DifferentialGeometry
