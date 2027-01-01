/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedCharts
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.LevelVelocity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.Interpolation
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Algebra
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative

/-! # Logarithmic level velocity in recentered Ricci charts

At a high regular level, the tensor `s ∂ₛHₛ` in any moving level
parametrization is the tangential pullback of Ricci divided by
`2(1-R)`, minus the metric `Hₛ`. Consequently smooth local control
of these geometric coefficients gives all of its intrinsic norm bounds.
-/

open Set Filter Manifold Metric
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantBlueprint.NormalEndChart
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓡 3
local notation "V₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, V₄)
local notation "S" => sphere (0 : V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

private theorem centered_metric (G : SmoothRiemannianMetric I₃ E₃)
    (v : Fin 2 → CoordinateIdx (𝕜 := ℝ) E₃) :
    centeredTensorComponent (metricTensorField G) v = chartGramOnE (I := I₃) G 0 (v 0) (v 1) := by
  funext z
  unfold centeredTensorComponent
  rw [metricTensorField_apply]
  rfl

private theorem centered_component_smooth
    (A : Tensor0SField (I := I₃) (M := E₃) ∞ 2) (v : Fin 2 → CoordinateIdx (𝕜 := ℝ) E₃) :
    ContDiff ℝ ∞ (centeredTensorComponent A v) := by
  apply contDiffOn_univ.mp
  apply tensor_field_chart_components_contDiffOn A (0 : E₃) _ v
  simp

/-- The Ricci tensor of the physical soliton restricted to the true tangent
spaces of a high level, transported by the normal-flow identification. -/
def tangentialRicci (s : Ioi C.start) : Tensor0SField (I := I₃) (M := S) ∞ 2 :=
  pullbackRicciField (C.levelSphereMap s) (C.levelSphereMap_smooth s.prop) g

private theorem velocity_chart {q : S} (e : CenteredLevelChart q) (s : Ioi C.start)
    (hs : ∀ θ : S, metricScalarAt g (C.levelSphereMap s θ) < 1)
    (x : E₃) (v : Fin 2 → TangentSpace I₃ x) :
    e.pullTensor ((s : ℝ) • C.levelMetricVelocity s) x v =
      (2 * (1 - metricScalarAt g (C.levelSphereMap s (e.chart x))))⁻¹ *
        e.pullTensor (C.tangentialRicci s) x v -
        (e.pullMetric (C.normalizedLevelMetric s)).inner x (v 0) (v 1) := by
  classical
  let y : S := e.chart x
  let w : Fin 2 → TangentSpace I₃ y := fun j => mfderiv I₃ I₃ e.chart x (v j)
  rw [CenteredLevelChart.pullTensor, CenteredLevelChart.pullTensor,
    pullbackTensor02FieldCross_apply, pullbackTensor02FieldCross_apply,
    restrictOpenTensor02Field_apply, restrictOpenTensor02Field_apply,
    CenteredLevelChart.pullMetric, DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner]
  change (s : ℝ) * (C.levelMetricVelocity s y w) =
    (2 * (1 - metricScalarAt g (C.levelSphereMap s y)))⁻¹ * C.tangentialRicci s y w -
    (C.normalizedLevelMetric s).inner y (w 0) (w 1)
  have hw : w = vec2 (I := I₃) (w 0) (w 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hw, C.levelMetricVelocity_apply s.prop hs]
  unfold tangentialRicci
  rw [pullbackRicciField_apply]
  rw [show vec2 (I := I₃) (w 0) (w 1) 0 = w 0 by rfl,
    show vec2 (I := I₃) (w 0) (w 1) 1 = w 1 by rfl]
  field_simp [(C.start_pos.trans s.prop).ne', (sub_pos.mpr (hs y)).ne']

/-- The unscaled ambient scalar measured in a local parametrization of the
true potential level. -/
def centeredLevelScalar {q : S} (e : CenteredLevelChart q) (s : Ioi C.start) (z : E₃) : ℝ :=
  metricScalarAt g (C.levelSphereMap s (e.chart ((extChartAt I₃ (0 : E₃)).symm z)))

private theorem centeredLevelScalar_smooth {q : S} (e : CenteredLevelChart q) (s : Ioi C.start) :
    ContDiff ℝ ∞ (C.centeredLevelScalar e s) := by
  have h := (metricScalar_smooth g).comp ((C.levelSphereMap_smooth s.prop).comp
    ((contMDiff_subtype_val (I := I₃) (U := e.domain)).comp e.chart.contMDiff))
  exact contMDiff_iff_contDiff.mp h

private theorem coefficient_convergence {s : ℕ → Ioi C.start} {q : ℕ → S}
    (e : ∀ n, CenteredLevelChart (q n)) (W : Set E₃) (hW : IsOpen W)
    (hR : ∀ n θ, metricScalarAt g (C.levelSphereMap (s n) θ) < 1 / 2)
    (h : MapCInfConvergenceOnCompacts W (fun n => C.centeredLevelScalar (e n) (s n))
      (fun _ => 0)) :
    MapCInfConvergenceOnCompacts W
      (fun n z => (2 * (1 - C.centeredLevelScalar (e n) (s n) z))⁻¹) (fun _ => (2 : ℝ)⁻¹) := by
  let u := fun n => C.centeredLevelScalar (e n) (s n)
  have hc (n : ℕ) : ContDiff ℝ ∞ (u n) := C.centeredLevelScalar_smooth (e n) (s n)
  have hsub := (mapCInfConvergence_const (U := W) (fun _ : E₃ => (1 : ℝ))).sub h
    (fun _ => contDiff_const) contDiff_const hc contDiff_const
  have hden := mapCInfConvergence_mul hW
    (mapCInfConvergence_const (U := W) (fun _ : E₃ => (2 : ℝ))) hsub
    (fun _ => contDiffOn_const) contDiffOn_const
    (fun n => (contDiff_const.sub (hc n)).contDiffOn) contDiffOn_const
  have hi := mapCInfConvergence_inv hW (δ := 1 / 2) (by norm_num) hden
    (fun n => (contDiff_const.mul (contDiff_const.sub (hc n))).contDiffOn) contDiffOn_const
    (fun n z _ => by
      have hz := hR n (e n |>.chart ((extChartAt I₃ (0 : E₃)).symm z))
      change 1 / 2 < 2 * (1 - metricScalarAt g (C.levelSphereMap (s n) _))
      linarith) (by norm_num)
  simpa using hi

/-- Convergence of the level metric, the tangential Ricci components and the
ambient scalar in moving charts gives convergence of the logarithmic velocity
in those same charts. This step uses the soliton formula for the velocity. -/
def moving_velocity_of_ricci {s : ℕ → Ioi C.start} {q : ℕ → S}
    (h : MovingLevelConvergence (fun n => C.normalizedLevelMetric (s n))
      (fun n => C.tangentialRicci (s n)) q)
    (hR : ∀ n θ, metricScalarAt g (C.levelSphereMap (s n) θ) < 1 / 2)
    (hscalar : MapCInfConvergenceOnCompacts h.window
      (fun n => C.centeredLevelScalar (h.charts n) (s n)) (fun _ => 0)) :
    MovingLevelConvergence (fun n => C.normalizedLevelMetric (s n))
      (fun n => (s n : ℝ) • C.levelMetricVelocity (s n)) q := by
  let a := fun n z => (2 * (1 - C.centeredLevelScalar (h.charts n) (s n) z))⁻¹
  have ha := C.coefficient_convergence h.charts _ h.open_window hR hscalar
  have hac (n : ℕ) : ContDiff ℝ ∞ (a n) := by
    apply (contDiff_const.mul (contDiff_const.sub (C.centeredLevelScalar_smooth _ _))).inv
    intro z
    exact (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr
      ((hR n _).trans (by norm_num : (1 / 2 : ℝ) < 1)))).ne'
  refine ⟨h.charts, h.metricLimit, (2 : ℝ)⁻¹ • h.tensorLimit - metricTensorField h.metricLimit,
    h.window, h.open_window, h.in_chart, h.contains_center, h.gram, ?_⟩
  intro v
  let A := fun n => (h.charts n).pullTensor (C.tangentialRicci (s n))
  let B := fun n => (h.charts n).pullMetric (C.normalizedLevelMetric (s n))
  have hprod := mapCInfConvergence_mul h.open_window ha (h.tensor v)
    (fun n => (hac n).contDiffOn) contDiffOn_const
    (fun n => (centered_component_smooth (A n) v).contDiffOn)
    (centered_component_smooth h.tensorLimit v).contDiffOn
  have hG := h.gram (v 0) (v 1)
  have hres := hprod.sub hG
    (fun n => (hac n).mul (centered_component_smooth (A n) v))
    (contDiff_const.mul (centered_component_smooth h.tensorLimit v))
    (fun n => (centered_metric (B n) v) ▸ centered_component_smooth _ v)
    ((centered_metric h.metricLimit v) ▸ centered_component_smooth _ v)
  convert hres using 2
  · rename_i n
    funext z
    exact C.velocity_chart (h.charts n) (s n)
      (fun θ => (hR n θ).trans (by norm_num)) _ _
  · rename_i z
    change (2 : ℝ)⁻¹ * centeredTensorComponent h.tensorLimit v z -
      centeredTensorComponent (metricTensorField h.metricLimit) v z = _
    rw [centered_metric]

private theorem jetNorm_scaled (G : SmoothRiemannianMetric I₃ S)
    (A : Tensor0SField (I := I₃) (M := S) ∞ 2) (s : ℝ) (j : ℕ) (x : S) :
    tensor02CovDerivNormWith j (s • A) G G x = |s| * tensor02CovDerivNormWith j A G G x := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis G x
  have h := metricInverseInBasis_of_orthonormal G b hb
  rw [tensor02CovDerivNormWith_eq_iterCov (s • A) G j b h,
    tensor02CovDerivNormWith_eq_iterCov A G j b h, Geometry.Tensor.iterCov_smul]
  exact sqrt_normSq0S_smul G x (2+j) s _

/-- Every derivative of the actual level velocity, multiplied by height, is
uniformly bounded if along every sequence of escaping pointed levels one can
recenter smooth metric, tangential Ricci and scalar charts. The charts may
change freely with the sequence, the height and the angular center. -/
theorem velocity_jets_bounded_of_unmarked_ricci_charts
    (hc : ∀ (s : ℕ → Ioi C.start), Tendsto (fun n => (s n : ℝ)) atTop atTop →
      ∀ q : ℕ → S, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ h : MovingLevelConvergence
        (fun n => C.normalizedLevelMetric (s (σ n))) (fun n => C.tangentialRicci (s (σ n)))
        (fun n => q (σ n)),
        (∀ n θ, metricScalarAt g (C.levelSphereMap (s (σ n)) θ) < 1 / 2) ∧
        MapCInfConvergenceOnCompacts h.window
          (fun n => C.centeredLevelScalar (h.charts n) (s (σ n))) (fun _ => 0))
    (j : ℕ) : ∃ B ≥ 0, ∀ᶠ s in atTop, ∀ q, s * tensor02CovDerivNormWith j
      (C.levelMetricVelocity s) (C.normalizedLevelMetric s) (C.normalizedLevelMetric s) q ≤ B := by
  by_contra hn
  have hbad (n : ℕ) : ∃ s : Ioi C.start, (n : ℝ) ≤ s ∧ ∃ q : S,
      (n : ℝ) < (s : ℝ) * tensor02CovDerivNormWith j (C.levelMetricVelocity s)
        (C.normalizedLevelMetric s) (C.normalizedLevelMetric s) q := by
    by_contra! h
    apply hn
    refine ⟨n, Nat.cast_nonneg _, ?_⟩
    filter_upwards [eventually_gt_atTop C.start, eventually_ge_atTop (n : ℝ)] with s h₁ h₂
    exact h ⟨s, h₁⟩ h₂
  choose s hs q hq using hbad
  obtain ⟨σ, hσ, h, hR, hscalar⟩ := hc s (tendsto_atTop_mono hs tendsto_natCast_atTop_atTop) q
  let v := C.moving_velocity_of_ricci h hR hscalar
  let L := tensor02CovDerivNormWith j v.tensorLimit v.metricLimit v.metricLimit 0
  have hb := (v.tendsto_jetNorm j).eventually_lt_const (lt_add_one L)
  have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hσ.tendsto_atTop
  obtain ⟨i, hi', hj⟩ := (hb.and (hi.eventually_ge_atTop (L+1))).exists
  rw [jetNorm_scaled, abs_of_pos (C.start_pos.trans (s (σ i)).prop)] at hi'
  exact (not_lt_of_ge hj) ((hq (σ i)).trans hi')

end BryantBlueprint.NormalEndChart
