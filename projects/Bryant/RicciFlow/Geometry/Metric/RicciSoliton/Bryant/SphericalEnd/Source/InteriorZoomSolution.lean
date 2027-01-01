/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorTangentSelfsimilarity
import RicciFlow.Bamler.Structure.SelfsimilarScaling

/-! # Original closed Ricci tensors and kernels at the innermost zoom -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Regularity RicciFlow.Bamler.Entropy
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (E : InteriorTangentSequence B t Q)

theorem scale_pos (i : ℕ) : 0 < (E.scale i : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (E.nonzero i).out)

/-- The rescaled solution uses the entire original time interval so its two-sided
curvature radius has no artificial boundary at the marked pole. -/
abbrev zoomSolution (i : ℕ) := parabolicSolution (B.originalSolution (E.index i)) t
  ((E.scale i : ℝ)^2) (sq_pos_of_pos (E.scale_pos i)) (E.time_mem i)

/-- The actual normalized heat density in the same scale and time gauge. -/
abbrev zoomKernel (i : ℕ) := rescaledKernel (Module.finrank ℝ (Euc 4))
  (B.normalizedKernel (E.index i)) ((E.scale i : ℝ)^2) t

/-- The geometric curvature radii of the zoomed solutions at the tangent pole go to zero. -/
theorem tendsto_zoom_radius :
    Tendsto (fun i => curvatureRadius (E.zoomSolution i) (E.point i).val 0) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun i : ℕ => ENNReal.ofReal (((i : ℝ)+1)⁻¹)) atTop (𝓝 0) := by
    simpa only [one_div, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀ (fun _ => bot_le)
  intro i
  have he := curvatureRadius_parabolicSolution (B.originalSolution (E.index i)) t _
    (sq_pos_of_pos (E.scale_pos i)) (E.time_mem i) 0 (E.point i).val
  simp only [parabolicTime_zero, Real.sqrt_sq (E.scale_pos i).le] at he
  refine he.trans_le ?_
  refine (mul_le_mul_right (E.radius_bound i).le (ENNReal.ofReal (E.scale i : ℝ))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (E.scale_pos i).le]
  congr 1
  field_simp [(E.scale_pos i).ne']

/-- At all fixed positive scales the geometric Ricci flows and their actual scaled kernels
satisfy Bamler's almost-selfsimilarity estimates. -/
theorem eventually_zoom_isAlmostSelfsimilar {ε r : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    ∀ᶠ i in atTop, IsAlmostSelfsimilar (E.zoomSolution i) (E.zoomKernel i)
      0 ε r (E.point i).val := by
  filter_upwards [E.eventually_isAlmostSelfsimilar hε hr] with i hi
  let a : ℝ := E.scale i
  have ha : 0 < a := E.scale_pos i
  have hs : splittingStart t ε (r/a) < t := (splitting_time_order hε.1 hε.2 (div_pos hr ha)).1.trans
    (splitting_time_order hε.1 hε.2 (div_pos hr ha)).2
  have hK := B.rescaled (E.index i) _ _ hs hi.time_domain
  have hz := hi.rescaled hK le_rfl le_rfl (sq_pos_of_pos ha) t (E.time_mem i)
  have hr' : a * (r/(E.scale i : ℝ)) = r := by change a*(r/a) = r; field_simp
  simpa only [sub_self, mul_zero, Real.sqrt_sq ha.le, hr'] using hz

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
