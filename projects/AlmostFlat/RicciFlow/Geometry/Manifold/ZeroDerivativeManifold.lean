/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.ZeroDerivativeTarget

/-! # Local constancy from zero derivative between actual manifolds -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set Filter
open scoped Manifold Topology
namespace Manifold
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A map between actual manifolds with zero derivative on an open domain is
locally constant there. Only the source is assumed boundaryless. -/
theorem eventually_eq_of_mfderiv_eq_zero_on_manifold {f : N → M} {U : Set N}
    (hU : IsOpen U) (hf : MDifferentiableOn J I f U)
    (hdf : ∀ x ∈ U, mfderiv J I f x = 0) {p : N} (hp : p ∈ U) :
    ∀ᶠ x in 𝓝 p, f x = f p := by
  let c := extChartAt J p
  let V : Set P := c.target ∩ c.symm ⁻¹' U
  have hV : IsOpen V := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) hU
  have hpV : c p ∈ V :=
    ⟨mem_extChartAt_target p, by simpa only [mem_preimage, c.left_inv (mem_extChartAt_source p)]⟩
  have hsymm (z : P) (hz : z ∈ V) : MDifferentiableAt 𝓘(ℝ, P) J c.symm z :=
    (mdifferentiableWithinAt_extChartAt_symm hz.1).mdifferentiableAt
      (by simp [J.range_eq_univ])
  have hfc (z : P) (hz : z ∈ V) : MDifferentiableAt J I f (c.symm z) :=
    (hf _ hz.2).mdifferentiableAt (hU.mem_nhds hz.2)
  have hcomp : MDifferentiableOn 𝓘(ℝ, P) I (f ∘ c.symm) V :=
    fun z hz => ((hfc z hz).comp z (hsymm z hz)).mdifferentiableWithinAt
  have hzero (z : P) (hz : z ∈ V) : mfderiv 𝓘(ℝ, P) I (f ∘ c.symm) z = 0 := by
    rw [mfderiv_comp z (hfc z hz) (hsymm z hz), hdf _ hz.2, ContinuousLinearMap.zero_comp]
  have heq := eventually_eq_of_mfderiv_eq_zero hV hcomp hzero hpV
  filter_upwards [(continuousAt_extChartAt p).tendsto.eventually heq,
    extChartAt_source_mem_nhds (I := J) p] with x hx hxc
  change f (c.symm (c x)) = f (c.symm (c p)) at hx
  simpa only [c.left_inv hxc,
    c.left_inv (mem_extChartAt_source p)] using hx

end Manifold
