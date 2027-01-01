/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
import RicciFlow.Geometry.Operator.HeatBochnerSource
/-!
# Actual evolving Bochner identity with a scalar source

The metric derivative is the derivative of the supplied metric, not an independent
curvature variable. Only interior time derivatives are required.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
/-- Bochner with source and the derivative of the actual evolving metric. -/
theorem heat_gradient_sq_evolution_with_source
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t r : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (hr : r ∈ Ioo s t) (S : M → ℝ)
    (hforward : ∀ y : M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y + S y) r)
    (x : M) (hS : MDifferentiableAt I 𝓘(ℝ) S x) :
    deriv (fun q => (g q).inner x (gradientFun (g q) (u q) x)
      (gradientFun (g q) (u q) x)) r -
      laplacian (LeviCivita (g r)) (g r)
        (fun y => (g r).inner y (gradientFun (g r) (u r) y)
          (gradientFun (g r) (u r) y)) x =
      2 * (g r).inner x (gradientFun (g r) S x) (gradientFun (g r) (u r) x) -
      2 * normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x) -
        (deriv (fun q => (g q).inner x (gradientFun (g r) (u r) x)
          (gradientFun (g r) (u r) x)) r +
          2 * ricciTensor (g r) x (gradientFun (g r) (u r) x)
            (gradientFun (g r) (u r) x)) := by
  let Q : Tensor0SSpace 2 I x :=
    (-1/2 : ℝ) • deriv (fun q => metricTensorField (g q) x) r
  have hd (X Y : TangentSpace I x) :
      HasDerivAt (fun q => (g q).inner x X Y)
        ((deriv (fun q => metricTensorField (g q) x) r) (vec2 X Y)) r := by
    have hm := ((metricTensorField_contDiffOn_time g (Icc a b) hg.contMDiffOn x).contDiffAt
      (Icc_mem_nhds (has.trans_lt hr.1) (hr.2.trans_le htb))).differentiableAt (by simp)
    have he := (tensor0SEvalCLM (vec2 X Y)).hasFDerivAt.comp_hasDerivAt r hm.hasDerivAt
    change HasDerivAt (fun q => (metricTensorField (g q) x) (vec2 X Y))
      ((deriv (fun q => metricTensorField (g q) x) r) (vec2 X Y)) r at he
    simpa only [metricTensorField_apply,
      vec2, Fin.isValue, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] using he
  have hgd (X Y : TangentSpace I x) :
      HasDerivAt (fun q => (g q).inner x X Y) (-2 * Q (vec2 X Y)) r := by
    have he : -2 * Q (vec2 X Y) =
        (deriv (fun q => metricTensorField (g q) x) r) (vec2 X Y) := by
      dsimp only [Q]
      rw [smul_apply]
      simp only [smul_eq_mul]
      ring
    rw [he]
    exact hd X Y
  have huf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) := by
    rw [← contMDiffOn_univ]
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr,mem_univ y⟩)
  have h := heat_norm_gradient_evolution_with_source isOpen_Ioo hr g (hu.of_le (by simp))
    huf x hS Q hgd hforward
  rw [hessianSec_eq_hessTensorAt] at h
  dsimp only [Q] at h
  rw [smul_apply,metricRicciAt_apply_eq_ricciTensor] at h
  simp only [smul_eq_mul] at h
  rw [← (hd (gradientFun (g r) (u r) x) (gradientFun (g r) (u r) x)).deriv] at h
  change deriv (fun q => (g q).inner x (gradientFun (g q) (u q) x)
    (gradientFun (g q) (u q) x)) r -
      laplacian (LeviCivita (g r)) (g r)
        (fun y => (g r).inner y (gradientFun (g r) (u r) y)
          (gradientFun (g r) (u r) y)) x = _ at h
  linarith

end RicciFlow.Analysis.Heat.Evolving

