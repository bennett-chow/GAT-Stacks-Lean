/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.Ray

/-! # Restricting a normal-flow chart to positive translated potential -/

noncomputable section
open Set Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Shrinking the end at the level of a positive translated potential retains exactly
the same total maps, hence all their Cartesian jets coincide. -/
theorem hasMatchedEnd_of_shell {B a : ℝ → ℝ} {c : ℝ}
    (hsc : ShellJetDecay (fun x => metricScalarAt g (C.chart x) - B (‖x‖ + c)))
    (hmetric : ∀ v w, ShellJetDecay (fun x => chartForm g C.chart x v w - shellForm B a c x v w)) :
    HasMatchedEnd g f B a c := by
  let S := max C.start (1 - c)
  have hS : C.start ≤ S := le_max_left ..
  have hSc : 0 < S + c := by have := le_max_right C.start (1 - c); dsimp [S]; linarith
  let U := {x : Euc 4 | S < ‖x‖}
  let V := {p : M | S < f p}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hV : IsOpen V := isOpen_lt continuous_const f.contMDiff.continuous
  have hUsub : U ⊆ C.chart.source := fun x hx => (C.source_iff x).mpr (hS.trans_lt hx)
  have hVsub : V ⊆ C.chart.target := by
    rw [C.target_eq]
    exact fun x hx => hS.trans_lt hx
  have image : C.chart.toPartialEquiv.IsImage U V := by
    intro x hx
    change S < f (C.chart x) ↔ S < ‖x‖
    rw [C.potential_eq x hx]
  let φ : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞ :=
    { toPartialEquiv := image.restr
      open_source := C.chart.open_source.inter hU
      open_target := C.chart.open_target.inter hV
      contMDiffOn_toFun := C.chart.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := C.chart.contMDiffOn_invFun.mono inter_subset_left }
  refine ⟨S, φ, C.start_pos.trans_le hS, hSc, inter_eq_right.mpr hUsub,
    inter_eq_right.mpr hVsub, fun x hx => C.potential_eq x hx.1,
    fun _ hx _ hv => C.mixed_zero hx.1 hv, hsc, hmetric⟩

end BryantBlueprint.NormalEndChart
