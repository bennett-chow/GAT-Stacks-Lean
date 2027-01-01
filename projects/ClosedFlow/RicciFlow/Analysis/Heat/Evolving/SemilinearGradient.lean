/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.BochnerSource
import RicciFlow.Analysis.Parabolic.CompactDriftComparison
import RicciFlow.Geometry.Operator.Gradient.ParametricRegularity
/-!
# Gradient decay for the semilinear quantile equation

For the actual equation Box u = -u |grad u|², super-Ricci Bochner and compact
drift comparison give 2(T+r-s)|grad u|² <= 1. The weight may vanish initially.
Only interior PDE derivatives are used; the closed-slab jets give endpoint continuity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
/-- Super-Ricci Bochner gives the actual quadratic gradient absorption with its drift. -/
theorem semilinear_gradient_sq_drift_le
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t r : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (hr : r ∈ Ioo s t)
    (hforward : ∀ y : M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y -
        u r y * (g r).inner y (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y)) r)
    (hSR : ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    deriv (fun q => (g q).inner x (gradientFun (g q) (u q) x)
      (gradientFun (g q) (u q) x)) r -
    laplacian (LeviCivita (g r)) (g r)
      (fun y => (g r).inner y (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y)) x -
    (g r).inner x ((-2 * u r x) • gradientFun (g r) (u r) x)
      (gradientFun (g r)
        (fun y => (g r).inner y (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y)) x) ≤
      -2 * ((g r).inner x (gradientFun (g r) (u r) x) (gradientFun (g r) (u r) x))^2 := by
  let N : M → ℝ := fun y => (g r).inner y
    (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y)
  have huf : ContMDiff I 𝓘(ℝ) ∞ (u r) := by
    rw [← contMDiffOn_univ]
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr,mem_univ y⟩)
  have hN : ContMDiff I 𝓘(ℝ) ∞ N := by
    have h := normGradSqFun_contMDiff (g r) huf
    change ContMDiff I 𝓘(ℝ) ∞
      (fun y => (g r).inner y (gradFun (g r) (u r) y) (gradFun (g r) (u r) y)) at h
    simpa only [← gradient_eq_gradFun] using h
  have he := heat_gradient_sq_evolution_with_source hg has htb u hu hr
    (fun y => -(u r y * N y)) (fun y => by simpa only [sub_eq_add_neg] using hforward y)
    x ((huf.mul hN).neg.mdifferentiableAt (by simp))
  have hneg := gradientFun_neg (g r) ((huf.mul hN).mdifferentiableAt (x := x) (by simp))
  simp only [Pi.mul_def, Pi.neg_def] at hneg
  rw [hneg,
    gradientFun_mul (g r) (huf.mdifferentiableAt (by simp)) (hN.mdifferentiableAt (by simp))] at he
  simp only [map_neg,map_add,map_smul,neg_apply,add_apply,smul_apply,smul_eq_mul] at he
  have hs := hSR x (gradientFun (g r) (u r) x)
  have hn := normSq0S_nonneg (g r) x 2 (hessTensorAt (g r) (u r) x)
  rw [(g r).symm x (gradientFun (g r) N x) (gradientFun (g r) (u r) x)] at he
  change deriv (fun q => (g q).inner x (gradientFun (g q) (u q) x)
    (gradientFun (g q) (u q) x)) r -
    laplacian (LeviCivita (g r)) (g r) N x -
    (g r).inner x ((-2 * u r x) • gradientFun (g r) (u r) x)
      (gradientFun (g r) N x) ≤ -2 * N x ^ 2
  simp only [map_smul,smul_apply,smul_eq_mul]
  dsimp only [N] at *
  nlinarith only [he,hs,hn]
end RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
/-- Sharp weighted gradient comparison for the quantile equation, also with zero initial weight. -/
theorem semilinear_weighted_gradient_sq_le_one
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t T : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b) (hT : 0 ≤ T)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s t ×ˢ univ))
    (hforward : ∀ r ∈ Ioo s t, ∀ y : M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y -
        u r y * (g r).inner y (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y)) r)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hinit : ∀ x, 2 * T * (g s).inner x
      (gradientFun (g s) (u s) x) (gradientFun (g s) (u s) x) ≤ 1) :
    ∀ r ∈ Icc s t, ∀ x, 2 * (T + r - s) *
      (g r).inner x (gradientFun (g r) (u r) x) (gradientFun (g r) (u r) x) ≤ 1 := by
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    { metric := g
      connection := fun r => LeviCivita (g r)
      metricCompatible := fun r => leviCivitaConnectionOfMetric_isMetricCompatible (g r) }
  let N : ℝ → M → ℝ := fun r y => (g r).inner y
    (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y)
  have hui : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry u) (Ioo s t ×ˢ univ) :=
    hu.mono (fun p hp => ⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2⟩)
  have hNj := RicciFlow.Geometry.Metric.Parameter.contMDiffOn_gradient_norm_sq g isOpen_Ioo
    (hg.contMDiffOn.mono (fun p hp =>
      ⟨⟨has.trans hp.1.1.le,hp.1.2.le.trans htb⟩,hp.2⟩)) hui
  have hNc : ContinuousOn (Function.uncurry N) (Icc s t ×ˢ univ) :=
    gradient_norm_sq_continuousOn_family g
      (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
      _ hu
  apply compact_drift_quadratic_decay G s t T hT
    (fun r y => (-2 * u r y) • gradientFun (g r) (u r) y) N hNc
  · intro r hr
    rw [← contMDiffOn_univ]
    exact (hNj.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr,mem_univ y⟩)).of_le (by simp)
  · intro r hr x
    have h := hNj.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun q (hq : q ∈ Ioo s t) => ⟨hq,mem_univ x⟩)
    exact (h.contDiffOn.contDiffAt (Ioo_mem_nhds hr.1 hr.2)).differentiableAt (by simp)
  · exact fun r _ x => metric_inner_self_nonneg (g r) x _
  · intro r hr x
    exact semilinear_gradient_sq_drift_le hg has htb u hui hr
      (hforward r hr) (hSR r hr) x
  · exact hinit
end RicciFlow.Analysis.Heat.Evolving

