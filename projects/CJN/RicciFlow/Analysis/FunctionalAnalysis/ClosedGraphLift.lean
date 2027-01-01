/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Continuous linear lifts through injective maps

Range containment gives an algebraic lift. Injectivity of the target map and
continuity of both maps make its graph closed, so the lift is continuous when
its source and target are Banach spaces.
-/

noncomputable section
open Filter Topology

namespace ContinuousLinearMap
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A continuous linear map with range in that of an injective continuous linear map
between Banach spaces has a unique continuous linear lift. The intermediate range
need not be closed: continuity follows from the closed graph theorem. -/
theorem exists_unique_lift_of_range_le (T : E →L[𝕜] G) (A : F →L[𝕜] G)
    (hA : Function.Injective A) (h : T.range ≤ A.range) :
    ∃! R : E →L[𝕜] F, A.comp R = T := by
  let e : F ≃ₗ[𝕜] A.range := LinearEquiv.ofInjective A.toLinearMap hA
  let L : E →ₗ[𝕜] F := e.symm.toLinearMap.comp
    (T.toLinearMap.codRestrict A.range (fun x => h (T.mem_range_self x)))
  have hL (x : E) : A (L x) = T x := by
    exact congrArg Subtype.val (e.apply_symm_apply ⟨T x, h (T.mem_range_self x)⟩)
  have hc : Continuous L := by
    apply L.continuous_of_seq_closed_graph
    intro u x y hu hv
    apply hA
    rw [hL]
    have hAu : Tendsto (fun j => A (L (u j))) atTop (𝓝 (A y)) :=
      (A.continuous.tendsto y).comp hv
    simp_rw [hL] at hAu
    exact tendsto_nhds_unique hAu ((T.continuous.tendsto x).comp hu)
  let R : E →L[𝕜] F := ⟨L, hc⟩
  refine ⟨R, ContinuousLinearMap.ext hL, ?_⟩
  intro S hS
  ext x
  apply hA
  change A (S x) = A (L x)
  rw [hL]
  exact congrArg (fun B : E →L[𝕜] G => B x) hS
end ContinuousLinearMap
