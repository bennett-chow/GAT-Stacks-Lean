/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.QuotientInformation

/-! # Upper differential inequality for the information density -/
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Potential-adjusted information production under an upper bound on `Q - Ric`
and a bound on the squared potential gradient. Neither coefficient depends on
the amplitude of the positive solution. -/
theorem potential_information_evolution_le
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M) {u : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (q : M → ℝ) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hpos : ∀ r ∈ U, ∀ y : M, 0 < u r y) (x : M)
    (Q : Tensor0SSpace 2 I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * Q (vec2 X Y)) t)
    (hheat : ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (metricCov (g t)) (g t) (u t) y - q y * u t y) t)
    (K G : ℝ)
    (hQ : ∀ v : TangentSpace I x,
      Q (vec2 v v) - metricRicciAt (g t) x (vec2 v v) ≤
        K * (g t).inner x v v)
    (hqgrad : (g t).inner x (gradientFun (g t) q x) (gradientFun (g t) q x) ≤ G) :
    deriv (fun r => (g r).inner x (gradientFun (g r) (u r) x)
      (gradientFun (g r) (u r) x) / u r x) t -
      laplacian (metricCov (g t)) (g t)
        (fun z => (g t).inner z (gradientFun (g t) (u t) z)
          (gradientFun (g t) (u t) z) / u t z) x +
      q x * ((g t).inner x (gradientFun (g t) (u t) x)
        (gradientFun (g t) (u t) x) / u t x) ≤
      (2 * K + 1) * ((g t).inner x (gradientFun (g t) (u t) x)
        (gradientFun (g t) (u t) x) / u t x) + G * u t x := by
  rw [potential_information_evolution hU ht g hF hu q hq hpos x Q hg hheat]
  rw [norm_gradient_sq_div_eq_mul_log (g t) (hu.mdifferentiable (by simp) x)
    (hpos t ht x).ne']
  let v := gradientFun (g t) (fun y => Real.log (u t y)) x
  let w := gradientFun (g t) q x
  have hyoung : -2 * (g t).inner x w v ≤ (g t).inner x w w + (g t).inner x v v := by
    have hh := metric_inner_self_nonneg (g t) x (w + v)
    simp only [map_add, add_apply] at hh
    rw [(g t).symm x v w] at hh
    linarith
  have hy := mul_le_mul_of_nonneg_left (hyoung.trans (add_le_add_left hqgrad _))
    (hpos t ht x).le
  have hc := mul_le_mul_of_nonneg_left (hQ v)
    (show 0 ≤ (2 : ℝ) * u t x from mul_nonneg (by norm_num) (hpos t ht x).le)
  have hn := normSq0S_nonneg (g t) x 2
    (hessianSec (metricCov (g t)) (metricCov_smooth (g t))
      (fun y => Real.log (u t y))
      (by
        rw [← contMDiffOn_univ]
        exact hu.contMDiffOn.log (fun y _ => (hpos t ht y).ne')) x)
  have hneg := mul_nonpos_of_nonpos_of_nonneg
    (by nlinarith [hpos t ht x] : -2 * u t x ≤ 0) hn
  dsimp only [v, w] at hy hc
  nlinarith only [hy, hc, hneg]

end RicciFlow.Analysis.Parabolic
