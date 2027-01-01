/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.NearbyMetrics
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Distance
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Frame
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean

/-! # Two-point metric approximation at the center of an orbifold uniformizer -/
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

private theorem mfderiv_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) L x = L := mfderiv_eq_fderiv.trans L.fderiv

def centerNorm (g : RiemannianMetric A) (p : X) (z : V) : ℝ :=
  Real.sqrt ((g.lift p).inner (A.chart p).origin z z)

theorem centerNorm_sq (g : RiemannianMetric A) (p : X) (z : V) :
    g.centerNorm p z ^ 2 = (g.lift p).inner (A.chart p).origin z z := by
  exact Real.sq_sqrt (metric_inner_self_nonneg (g.lift p) (A.chart p).origin z)

set_option maxHeartbeats 750000 in
-- Comparing derivatives in the lifted tangent model with the frozen linear frame is costly.
/-- At any multiplicative accuracy greater than one, both distances between
all pairs in a sufficiently small chart neighborhood compare with their
linear chord norm measured in the actual metric tensor at the center. -/
theorem exists_chartEDist_centerNorm_nhds (g : RiemannianMetric A) (p : X)
    {k : ℝ} (hk : 1 < k) :
    ∃ W ∈ 𝓝 (A.chart p).origin, ∀ x ∈ W, ∀ y ∈ W,
      g.chartEDist p x y ≤ ENNReal.ofReal k * ENNReal.ofReal (g.centerNorm p (x.val - y.val)) ∧
      ENNReal.ofReal (g.centerNorm p (x.val - y.val)) ≤ ENNReal.ofReal k * g.chartEDist p x y := by
  let G := g.lift p
  let o := (A.chart p).origin
  let U := ballOpen (A.chart p).radius
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let L : V ≃L[ℝ] E := (euclideanNormalFrame G o).symm
  let D := L.toDiffeomorph
  let H₀ := Diffeomorph.pullbackMetricCross (standardEuclideanMetric E) D
  let H := H₀.restrictOpen U
  have hnorm (v : V) : g.centerNorm p v = ‖L v‖ := by
    have h := euclideanNormalFrame_inner G o (L v) (L v)
    change G.inner o (L.symm (L v)) (L.symm (L v)) = inner ℝ (L v) (L v) at h
    rw [L.symm_apply_apply,real_inner_self_eq_norm_sq] at h
    exact (congrArg Real.sqrt h).trans (Real.sqrt_sq (norm_nonneg _))
  have he (v : V) : G.inner o v v = H.inner o v v := by
    change G.inner o v v = H₀.inner (0 : V) v v
    erw [Diffeomorph.pullbackMetricCross_inner]
    change G.inner o v v = inner ℝ (mfderiv model 𝓘(ℝ, E) L 0 v) (mfderiv model 𝓘(ℝ, E) L 0 v)
    have hd : mfderiv model 𝓘(ℝ, E) L (0 : V) = L.toContinuousLinearMap :=
      mfderiv_linear L.toContinuousLinearMap (0 : V)
    rw [hd]
    change G.inner o v v = inner ℝ (L v : E) (L v)
    exact (g.centerNorm_sq p v).symm.trans
      ((congrArg (· ^ 2) (hnorm v)).trans (real_inner_self_eq_norm_sq (L v)).symm)
  obtain ⟨K,hK,hfixed⟩ := exists_mem_nhds_riemannianEDistOf_restrictOpen_eq H₀ U o
  obtain ⟨W,hW,h₁⟩ := exists_nhds_edistOf_le_of_inner_eq_at G H o he hk
  obtain ⟨Z,hZ,h₂⟩ := exists_nhds_edistOf_le_of_inner_eq_at H G o (fun v => (he v).symm) hk
  have hK' : (Subtype.val : U → V) ⁻¹' K ∈ 𝓝 o := continuous_subtype_val.continuousAt hK
  refine ⟨(Subtype.val ⁻¹' K) ∩ (W ∩ Z),inter_mem hK' (inter_mem hW hZ),?_⟩
  intro x hx y hy
  have hxy : riemannianEDistOf H x y = ENNReal.ofReal (g.centerNorm p (x.val - y.val)) := by
    change riemannianEDistOf (H₀.restrictOpen U) x y = _
    rw [hfixed x y hx.1 hy.1,edistOf_pullbackMetricCross,riemannianEDistOf_standardEuclideanMetric,
      edist_dist,dist_eq_norm,hnorm,map_sub]
    rfl
  exact ⟨(h₁ x hx.2.1 y hy.2.1).trans_eq (congrArg (ENNReal.ofReal k * ·) hxy),
    hxy.symm.trans_le (h₂ x hx.2.2 y hy.2.2)⟩

end BryantOrbifold.RiemannianMetric
