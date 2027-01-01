/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.LevelMetric

/-! # Joint smoothness of the transported level metrics

In normal coordinates the bilinear form on the level of height `s` is
`s / 4` times the chart Gram matrix evaluated on the differentials of the
sphere inclusion. Each factor varies smoothly on the open end.
-/

noncomputable section
open Set Filter Manifold Metric
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry
namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
local notation "Sec" => ContMDiffSection (𝓡 3) (Euc 3) ∞ (TangentSpace (𝓡 3) : S → Type _)
local notation "P" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)

private theorem sphere_inclusion_velocity_smooth (Y : Sec) :
    ContMDiff (𝓡 3) I₄ ∞ (fun x : S => dIncl (n := 3) x (Y x)) := by
  have h := ((contMDiff_coe_sphere (m := ∞) (E := V) (n := 3)).contMDiff_tangentMap
    (le_refl _)).comp Y.contMDiff
  exact (contMDiff_snd_tangentBundle_modelSpace V I₄).comp h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Joint smoothness in height and angle of the actual level metric evaluated
on any two smooth tangent fields of the fixed link. -/
theorem normalizedLevelMetric_joint_smooth {s : ℝ} (h : C.start < s) (Y Z : Sec) (q : S) :
    ContMDiffAt P 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × S =>
      (C.normalizedLevelMetric p.1).inner p.2 (Y p.2) (Z p.2)) (s, q) := by
  have hx : ContMDiff P I₄ ∞ (fun p : ℝ × S => p.1 • (p.2 : V)) :=
    contMDiff_fst.smul ((contMDiff_coe_sphere (m := ∞) (E := V) (n := 3)).comp contMDiff_snd)
  have hgram := contMDiffAt_iff_contDiffAt.mpr (C.gram_smooth.contDiffAt
    (C.chart.open_source.mem_nhds (C.ray_mem h (norm_eq_of_mem_sphere q))))
  have hg : ContMDiffAt P _ ∞ (fun p : ℝ × S => C.gram (p.1 • (p.2 : V))) (s, q) :=
    hgram.comp (f := fun p : ℝ × S => p.1 • (p.2 : V)) (s, q) hx.contMDiffAt
  have he := (hg.clm_apply ((sphere_inclusion_velocity_smooth Y).comp contMDiff_snd).contMDiffAt)
    |>.clm_apply ((sphere_inclusion_velocity_smooth Z).comp contMDiff_snd).contMDiffAt
  have hc : ContMDiffAt P 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × S => p.1 / 4) (s, q) := by
    simp only [div_eq_mul_inv]
    exact (contMDiff_fst : ContMDiff P 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × S => p.1)).contMDiffAt.mul
      contMDiffAt_const
  apply (hc.mul he).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with p hp
  exact C.normalizedLevelMetric_inner hp p.2 (Y p.2) (Z p.2)

end BryantBlueprint.NormalEndChart
