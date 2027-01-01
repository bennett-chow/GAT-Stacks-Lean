/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.TransformationEvaluation
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! # The original parameter is the actual identity tangent coordinate -/

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace Homeomorph
variable {R M : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [TopologicalSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- In the actual evaluation atlas, the generating parameter map through
the identity has identity differential. This fixes the original model
coordinate and its norm, without an unspecified tangent equivalence. -/
theorem mfderiv_parameter_zero_of_evaluationCharts
    (G : Subgroup (M ≃ₜ M)) [TopologicalSpace G] [ChartedSpace R G]
    [IsManifold 𝓘(ℝ, R) ∞ G] (Φ : R → G) (p₀ : M)
    (e : PartialEquiv R M)
    (he : ∀ t ∈ e.source, (Φ t : M ≃ₜ M) p₀ = e t)
    (hchart : ∀ g : G, (chartAt R g).toPartialEquiv = evaluationChart G Φ p₀ e he g)
    (hzero : Φ 0 = 1) (hsource : 0 ∈ e.source) :
    mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) Φ 0 = ContinuousLinearMap.id ℝ R := by
  let d : PartialDiffeomorph 𝓘(ℝ, R) 𝓘(ℝ, R) G R ∞ := {
    toPartialEquiv := (chartAt R (1 : G)).toPartialEquiv
    open_source := (chartAt R (1 : G)).open_source
    open_target := (chartAt R (1 : G)).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }
  have hinv : (d.symm : R → G) = Φ := by
    funext t
    have h := congrArg (fun a : PartialEquiv G R => a.symm t) (hchart 1)
    exact h.trans (one_mul (Φ t))
  have htarget : (0 : R) ∈ d.target := by
    change (0 : R) ∈ (chartAt R (1 : G)).toPartialEquiv.target
    rw [hchart]
    exact hsource
  have hd0 : d.symm 0 = 1 := (congrFun hinv 0).trans hzero
  have hd : mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) d (1 : G) = ContinuousLinearMap.id ℝ R := by
    ext v
    change mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (chartAt R (1 : G)) 1 v = v
    rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source R (1 : G))]
    exact tangentCoordChange_self (I := 𝓘(ℝ, R)) (x := (1 : G)) (z := (1 : G))
      (v := v) (mem_extChartAt_source (I := 𝓘(ℝ, R)) (1 : G))
  have hcomp : (d ∘ d.symm) =ᶠ[𝓝 (0 : R)] id := by
    filter_upwards [d.open_target.mem_nhds htarget] with t ht
    exact d.toPartialEquiv.right_inv ht
  have hchain := mfderiv_comp (f := (d.symm : R → G)) (g := (d : G → R)) (0 : R)
    ((d.isLocalDiffeomorphAt _ _ ∞ (d.toPartialEquiv.map_target htarget)).mdifferentiableAt
      (by simp))
    ((d.symm.isLocalDiffeomorphAt _ _ ∞ htarget).mdifferentiableAt (by simp))
  have hcder : mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (d ∘ d.symm) 0 =
      ContinuousLinearMap.id ℝ R := by
    rw [hcomp.mfderiv_eq, mfderiv_id]
    ext v
    rfl
  rw [hcder, hd0, hd] at hchain
  change ContinuousLinearMap.id ℝ R = (ContinuousLinearMap.id ℝ R).comp
    (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) d.symm 0) at hchain
  rw [ContinuousLinearMap.id_comp, hinv] at hchain
  exact hchain.symm

end Homeomorph
