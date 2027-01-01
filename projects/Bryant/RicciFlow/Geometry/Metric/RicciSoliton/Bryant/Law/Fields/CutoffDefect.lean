/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ChartRadialCutoff
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.PointIntegral
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.TestLaplacian

/-! # Vanishing of the cutoff defect for bounded tangent fields at a chart center -/

noncomputable section
open Set Filter Metric Manifold MeasureTheory Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.CutoffProfile
open scoped ContDiff Topology Manifold
open BryantBlueprint
namespace BryantOrbifold.Chart
variable {X : Type*} [TopologicalSpace X] (c : Chart X)
private local instance : MeasurableSpace c.Domain := borel c.Domain
private local instance : BorelSpace c.Domain := ⟨rfl⟩
private local instance : LocallyCompactSpace c.Domain := ChartedSpace.locallyCompactSpace V _
local notation "volChart" => riemannianVolumeMeasure model c.Domain
local notation "Vec" => Cₛ^∞⟮model; V, (TangentSpace model : c.Domain → Type _)⟯

/-- For a bounded field, deleting a point has vanishing effect on adjoint
tests. This estimate uses neither a classical nor a weak derivative of the field. -/
theorem tendsto_integral_radialCutoff_drift (g : SmoothRiemannianMetric model c.Domain)
    (f : C^∞⟮model, c.Domain; ℝ⟯) (U : (z : c.Domain) → TangentSpace model z) {K : ℝ}
    (hU : ∀ z, √(g.inner z (U z) (U z)) ≤ K) (W : Vec) :
    Tendsto (fun r => ∫ z, Real.exp (f z) * g.inner z (U z)
      (weightedVectorLaplacian g (-f)
        (smoothSmul (c.radialCutoff r) (c.radialCutoff r).contMDiff W) z) ∂volChart g)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let H := c.radiusSquare
  let G := gradG g H
  let E := vectorPairing g G G
  let L := weightedVectorLaplacianSection g (-f) W
  let Y : Vec := smoothSmul (weightedLaplacian g (-f) H)
    (weightedLaplacian_contMDiff g (-f) H) W + (2 : ℝ) • smoothNablaAlong g G W
  let P := fun (Z : Vec) (z : c.Domain) => Real.exp (f z) * K * √(g.inner z (Z z) (Z z))
  have hP (Z : Vec) : Continuous (P Z) := ((Real.continuous_exp.comp f.contMDiff.continuous)
    |>.mul continuous_const).mul (vectorPairing g Z Z).contMDiff.continuous.sqrt
  let J := fun (Z : Vec) (z : c.Domain) => Real.exp (f z) * g.inner z (U z) (Z z)
  have hJ (Z : Vec) (z : c.Domain) : |J Z z| ≤ P Z z := by
    rw [show |J Z z| = Real.exp (f z) * |g.inner z (U z) (Z z)| by
      dsimp only [J]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]]
    dsimp [P]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact (g.abs_metric_inner_le_sqrt_metric_quadratic z _ _).trans
      (mul_le_mul_of_nonneg_right (hU z) (Real.sqrt_nonneg _))
  have hE0 : E c.origin = 0 := by
    change g.inner c.origin (gradFun g c.radiusSquare c.origin)
      (gradFun g c.radiusSquare c.origin) = 0
    rw [c.radiusSquare_gradient_origin g, map_zero]
  let B := fun y : ℝ × c.Domain => y.1 ^ 4 * P L y.2 +
    derivBound * y.1 ^ 2 * P Y y.2 + derivBound * |E y.2| * P W y.2
  have hB : Continuous B := by
    dsimp only [B]
    fun_prop (disch := first | exact hP _ | exact E.contMDiff.continuous)
  have hBo : B (0, c.origin) = 0 := by simp [B, hE0]
  let Z := fun r => smoothSmul (c.radialCutoff r) (c.radialCutoff r).contMDiff W
  apply c.tendsto_integral_small_ball g
  · intro r hr z hz
    have hzero : ∀ᶠ w in 𝓝 z, Z r w = (0 : TangentSpace model w) := by
      filter_upwards [(continuous_subtype_val.norm.continuousAt
        |>.eventually (Ioi_mem_nhds hz))] with w hw
      change (c.radialCutoff r w) • W w = 0
      rw [c.radialCutoff_zero hr (le_of_lt hw), zero_smul]
    have hL := (weightedVectorLaplacianSection_apply g (-f) (Z r) z).symm.trans
      (weightedVectorLaplacianSection_zero g (-f) (Z r) hzero)
    rw [hL, map_zero, mul_zero]
  intro t ht
  have ht' : B (0, c.origin) < t := by rwa [hBo]
  have hb := c.eventually_small_ball (hB.continuousAt.eventually_lt
    (continuousAt_const (y := t)) ht')
  filter_upwards [hb, self_mem_nhdsWithin] with r hr hrpos
  change 0 < r at hrpos
  intro z hz
  apply le_trans _ (hr z hz).le
  let s := H z
  let a := radialProfile r s
  let b := deriv (radialProfile r) s
  let d := deriv (deriv (radialProfile r)) s
  obtain ⟨ha, hb', hd⟩ := radialProfile_scaled_bounds hrpos s
  have hsplit : weightedVectorLaplacian g (-f) (Z r) z =
      a • L z + b • Y z + (d * E z) • W z := by
    have h := weightedVectorLaplacian_smoothProfile g (-f) H (radialProfile r)
      (radialProfile_smooth r) W z
    change weightedVectorLaplacian g (-f) (Z r) z = _ at h
    rw [h, show L z = _ from weightedVectorLaplacianSection_apply g (-f) W z]
    change (b * weightedLaplacian g (-f) H z + d * E z) • W z +
      (2 * b) • (LeviCivita g) W z (gradFun g H z) + _ =
      _ + b • (weightedLaplacian g (-f) H z • W z +
        (2 : ℝ) • (LeviCivita g) W z (gradFun g H z)) + _
    dsimp only [a, s, H]
    module
  change r ^ 4 * |Real.exp (f z) * g.inner z (U z) (weightedVectorLaplacian g (-f) (Z r) z)| ≤ _
  rw [hsplit]
  simp only [map_add, map_smul, smul_eq_mul]
  have hsum : Real.exp (f z) * (a * g.inner z (U z) (L z) +
      b * g.inner z (U z) (Y z) + (d * E z) * g.inner z (U z) (W z)) =
      a * J L z + b * J Y z + (d * E z) * J W z := by dsimp [J]; ring
  rw [hsum]
  calc
    _ ≤ r ^ 4 * ((|a| * |J L z| + |b| * |J Y z|) + (|d| * |E z|) * |J W z|) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h₁ := abs_add_le (a * J L z) (b * J Y z)
      have h₂ := abs_add_le (a * J L z + b * J Y z) ((d * E z) * J W z)
      simpa only [abs_mul] using h₂.trans (add_le_add h₁ (le_refl _))
    _ = (r ^ 4 * |a|) * |J L z| + (r ^ 4 * |b|) * |J Y z| +
        (r ^ 4 * |d|) * |E z| * |J W z| := by ring
    _ ≤ B (r, z) := add_le_add (add_le_add
      (mul_le_mul ha (hJ L z) (abs_nonneg _) (by positivity))
      (mul_le_mul hb' (hJ Y z) (abs_nonneg _) (mul_nonneg derivBound_nonneg (sq_nonneg _))))
      (mul_le_mul (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) (hJ W z) (abs_nonneg _)
        (mul_nonneg derivBound_nonneg (abs_nonneg _)))

end BryantOrbifold.Chart
