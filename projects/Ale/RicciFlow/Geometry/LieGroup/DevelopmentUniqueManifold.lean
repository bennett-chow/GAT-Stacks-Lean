/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InverseDifferential
import RicciFlow.Geometry.Manifold.ZeroDerivativeManifold
import Mathlib.Topology.LocallyConstant.Basic

/-! # Actual development uniqueness on a manifold source -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]

/-- Equal actual logarithmic differentials on a manifold give locally constant
right quotients. This is the actual transition law used in global continuation. -/
theorem eventually_mul_inv_eq_of_leftTrivializedDifferential_eq_on_manifold
    {f g : N → G} {U : Set N} (hU : IsOpen U)
    (hf : MDifferentiableOn J I f U) (hg : MDifferentiableOn J I g U)
    (hd : ∀ x ∈ U, leftTrivializedDifferential (I := I) (J := J) f x =
      leftTrivializedDifferential (I := I) (J := J) g x) {p : N} (hp : p ∈ U) :
    ∀ᶠ x in 𝓝 p, f x * (g x)⁻¹ = f p * (g p)⁻¹ := by
  have hi (x : N) (hx : x ∈ U) : MDifferentiableAt J I (fun y => (g y)⁻¹) x :=
    ((contMDiff_inv (I := I) (n := ∞)).mdifferentiableAt (by simp)).comp x
      ((hg x hx).mdifferentiableAt (hU.mem_nhds hx))
  have hq (x : N) (hx : x ∈ U) :
      MDifferentiableAt J I (fun y => f y * (g y)⁻¹) x :=
    ((contMDiff_mul I ∞).mdifferentiableAt (by simp)).comp x
      (((hf x hx).mdifferentiableAt (hU.mem_nhds hx)).prodMk (hi x hx))
  apply Manifold.eventually_eq_of_mfderiv_eq_zero_on_manifold hU
    (fun x hx => (hq x hx).mdifferentiableWithinAt) _ hp
  intro x hx
  have hzero := leftTrivializedDifferential_mul_inv
    ((hf x hx).mdifferentiableAt (hU.mem_nhds hx))
    ((hg x hx).mdifferentiableAt (hU.mem_nhds hx))
  rw [hd x hx, sub_self, ContinuousLinearMap.comp_zero] at hzero
  ext v
  have hh := leftTranslate_leftTrivializedDifferential
    (I := I) (J := J) (fun y => f y * (g y)⁻¹) x v
  rw [hzero] at hh
  exact hh.symm.trans (map_zero (leftTranslateTangentEquiv (I := I) (f x * (g x)⁻¹)))

/-- Global developments on a preconnected manifold differ by the single left
translation fixed by their values at one specified point. -/
theorem eq_left_mul_of_leftTrivializedDifferential_eq_on_manifold [PreconnectedSpace N]
    {f g : N → G} (hf : MDifferentiable J I f) (hg : MDifferentiable J I g)
    (hd : ∀ x, leftTrivializedDifferential (I := I) (J := J) f x =
      leftTrivializedDifferential (I := I) (J := J) g x) (p x : N) :
    f x = (f p * (g p)⁻¹) * g x := by
  have hq : IsLocallyConstant (fun y => f y * (g y)⁻¹) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro y
    exact eventually_mul_inv_eq_of_leftTrivializedDifferential_eq_on_manifold
      isOpen_univ hf.mdifferentiableOn hg.mdifferentiableOn (fun z _ => hd z) (mem_univ y)
  have heq := hq.apply_eq_of_preconnectedSpace x p
  calc
    f x = (f x * (g x)⁻¹) * g x := by simp [mul_assoc]
    _ = (f p * (g p)⁻¹) * g x := congrArg (fun a => a * g x) heq

end LieGroup
