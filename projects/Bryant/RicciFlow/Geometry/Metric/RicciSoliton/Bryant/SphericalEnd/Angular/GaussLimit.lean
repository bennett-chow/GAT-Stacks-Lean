/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.GaussDecay
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.GaussCylinder
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.ScalarLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.IntrinsicPinching

/-! # Every smooth fixed limit of the normalized potential levels has curvature one

Following the Gauss step in Law's Lemma 2.8, use the intrinsic cylinder limits
in a gradient-adapted ambient frame, then apply the Gauss equation to the actual
level immersion. Only convergence of the fixed marking through order two is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
local notation "L∞" => comap (norm : V → ℝ) atTop
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

private theorem levelAmbient_estimate (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates)
    (hleading : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ)))
    (hT : Tendsto (fun y => (f y) ^ 2 * normSq0S g y 2 (brendleDeviation g f y))
      (comap (f : M → ℝ) atTop) (𝓝 0))
    (s : ℕ → Ioi C.start) (hr : Tendsto (fun n => (s n : ℝ)) atTop atTop)
    (q : S) (X Y : TangentSpace (𝓡 3) q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, let H := C.normalizedLevelMetric (s n)
      |C.levelAmbientCurvature (s n) q X Y Y X -
        (H.inner q X X * H.inner q Y Y - H.inner q X Y * H.inner q X Y)| ≤
        (64*ε)*(H.inner q X X * H.inner q Y Y) := by
  have hx := C.level_sequence_tendsto_chart hr q
  have hscalar := (C.scalar_zero_of_leading hleading).comp hx
  have hcyl := C.rescaled_curvature_cylindrical_of_pinching hs hc hleading hT ε hε
  filter_upwards [hx.eventually hcyl,
    hscalar.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hcur hsmall
  let r : ℝ := s n
  let p := C.levelSphereMap r q
  let D := mfderiv (𝓡 3) I₄ (C.levelSphereMap r) q
  let H := C.normalizedLevelMetric r
  have hpos : 0 < r := C.start_pos.trans (s n).prop
  have hnorm : ‖r • (q : V)‖ = r := by simp [norm_smul, norm_eq_of_mem_sphere, abs_of_pos hpos]
  change metricScalarAt g p < 1/2 at hsmall
  have hgrad : gradFun g f p ≠ 0 := by
    intro hz
    have h := hs.hamilton p
    rw [hz, map_zero] at h
    change metricScalarAt g p + 0 = 1 at h
    linarith
  obtain ⟨a,e,ha,ha₂,he,hN⟩ := BryantComparison.exists_gradient_frame (g := g) (f := f) p hgrad
  have hhalf : 1/2 ≤ a := by
    by_contra! hlt
    nlinarith only [mul_self_lt_mul_self ha.le hlt, hs.hamilton p, ha₂, hsmall]
  have hslots := hcur a e hhalf he hN
  rw [hnorm] at hslots
  have horth (U : TangentSpace (𝓡 3) q) : g.inner p (D U) (e 0) = 0 := by
    have hz : g.inner p (D U) (gradFun g f p) = 0 :=
      (inner_gradFun_right g f p (D U)).trans (C.levelSphereMap_df (s n) q U)
    rw [hN, map_smul, smul_eq_mul, mul_eq_zero] at hz
    exact hz.resolve_left ha.ne'
  have h := cylindrical_sectional_estimate g p e he hε.le hslots (D X) (D Y) (horth X) (horth Y)
  have hmetric (U W : TangentSpace (𝓡 3) q) :
      g.inner p (D U) (D W) = (4*r) * H.inner q U W :=
    (C.inducedLevelMetric_inner (s n) q U W).symm.trans (scaleMetric_inner ..)
  rw [hmetric, hmetric, hmetric] at h
  change |(4*r)⁻¹ * metricRm04StandardAt g p (D X) (D Y) (D Y) (D X) -
    (H.inner q X X * H.inner q Y Y - H.inner q X Y * H.inner q X Y)| ≤
    (64*ε)*(H.inner q X X * H.inner q Y Y)
  have hp : 0 < 4*r^2 := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul]
  rw [abs_of_pos hp]
  convert h using 1
  · congr 1
    field_simp [hpos.ne']
  · ring

/-- The cylindrical ambient curvature contributes exactly the Gram determinant
of the fixed limit to every normalized tangential sectional numerator. -/
theorem tendsto_levelAmbientCurvature (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates)
    (hleading : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ)))
    (hT : Tendsto (fun y => (f y) ^ 2 * normSq0S g y 2 (brendleDeviation g f y))
      (comap (f : M → ℝ) atTop) (𝓝 0))
    (s : ℕ → Ioi C.start) (hr : Tendsto (fun n => (s n : ℝ)) atTop atTop)
    (L : SmoothRiemannianMetric (𝓡 3) S)
    (hL : MetricCPConvergenceOn univ 2 (fun n => C.normalizedLevelMetric (s n)) L L)
    (q : S) (X Y : TangentSpace (𝓡 3) q) :
    Tendsto (fun n => C.levelAmbientCurvature (s n) q X Y Y X) atTop
      (𝓝 (L.inner q X X * L.inner q Y Y - L.inner q X Y * L.inner q X Y)) := by
  let H (n : ℕ) := C.normalizedLevelMetric (s n)
  let G (n : ℕ) := (H n).inner q X X * (H n).inner q Y Y - (H n).inner q X Y * (H n).inner q X Y
  have hH (U W : TangentSpace (𝓡 3) q) : Tendsto (fun n => (H n).inner q U W) atTop
      (𝓝 (L.inner q U W)) := hL.tendsto_inner isCompact_univ (mem_univ q) U W
  have hprod := (hH X X).mul (hH Y Y)
  have hG := hprod.sub ((hH X Y).mul (hH X Y))
  let B := L.inner q X X * L.inner q Y Y + 1
  have hB : 0 < B := by
    dsimp only [B]
    linarith only [mul_nonneg (metric_inner_self_nonneg L q X) (metric_inner_self_nonneg L q Y)]
  have hb := hprod.eventually
    (gt_mem_nhds (show L.inner q X X * L.inner q Y Y < B from lt_add_one _))
  have hδ : Tendsto (fun n => C.levelAmbientCurvature (s n) q X Y Y X - G n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := ε / (64*B)
    have hd : 0 < d := by dsimp [d]; positivity
    filter_upwards [C.levelAmbient_estimate hs hc hleading hT s hr q X Y hd, hb] with n hn hprod
    rw [Real.dist_eq, sub_zero]
    have hbnd := mul_lt_mul_of_pos_left hprod (mul_pos (by norm_num : (0 : ℝ) < 64) hd)
    refine hn.trans_lt (hbnd.trans_eq ?_)
    unfold d
    field_simp [hB.ne']
  have h := hδ.add hG
  simpa only [Pi.add_apply, sub_add_cancel, zero_add, G, H] using! h

/-- Every fixed `C²` limiting metric on the sphere has sectional curvature one,
assuming the scalar and Ricci cylinder limits and the scaled ambient curvature bounds. -/
theorem fixed_limit_curvature_one (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0))
    (hlap : Tendsto (fun x => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ (C.chart x) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 0))
    (hric : Tendsto (fun x => normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 (1 / 3 : ℝ)))
    (L : SmoothRiemannianMetric (𝓡 3) S)
    (hL : ∀ ε > 0, ∀ᶠ s in atTop, metricDerivNormSupOn univ 2 (C.normalizedLevelMetric s) L L < ε) :
    ∀ (q : S) (X Y : TangentSpace (𝓡 3) q),
      metricRm04StandardAt L q X Y Y X =
        L.inner q X X * L.inner q Y Y - L.inner q X Y * L.inner q X Y := by
  have hleading := C.scalar_leading_of_cylindrical_curvature hs.soliton hR
    (Eventually.of_forall fun x => hs.scalar_pos (C.chart x)) hlap hric
  have hscale : Tendsto (fun y => f y * metricScalarAt g y) (comap (f : M → ℝ) atTop)
      (𝓝 (3/2 : ℝ)) := by
    apply C.tendsto_of_chart
    apply hleading.congr'
    filter_upwards [tendsto_comap.eventually_gt_atTop C.start] with x hx
    rw [C.potential_eq x ((C.source_iff x).mpr hx)]
  have hT := hs.brendleDeviation_initial_of_cylindrical_curvature hscale
    (C.tendsto_of_chart (u := metricScalarAt g) hR)
    (C.tendsto_of_chart (u := fun y => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ y /
      metricScalarAt g y^2) hlap)
    (C.tendsto_of_chart (u := fun y => normSq0S g y 2 (metricRicciAt g y) /
      metricScalarAt g y ^ 2) hric)
  let s (n : ℕ) : Ioi C.start := ⟨(n : ℝ) + (C.start+1), by
    change C.start < (n : ℝ) + (C.start+1)
    linarith only [Nat.cast_nonneg (α := ℝ) n]⟩
  have hr : Tendsto (fun n => (s n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hseq : MetricCPConvergenceOn univ 2 (fun n => C.normalizedLevelMetric (s n)) L L :=
    fun ε he => eventually_atTop.mp (hr.eventually (hL ε he))
  exact C.limit_curvature_one_of_gauss_limits s L hseq
    (C.tendsto_levelAmbientCurvature hs hc hleading hT s hr L hseq)
    (C.tendsto_levelShapeCurvature_zero hs hc hR s hr L hseq)

end BryantBlueprint.NormalEndChart
