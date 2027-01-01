/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.PotentialInformation

/-! # Quotient information evolution for an actual heat equation with potential -/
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

/-- Actual information quotient with its potential and gradient-potential terms. -/
theorem potential_information_evolution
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
      (laplacian (metricCov (g t)) (g t) (u t) y - q y * u t y) t) :
    deriv (fun r => (g r).inner x (gradientFun (g r) (u r) x)
      (gradientFun (g r) (u r) x) / u r x) t -
      laplacian (metricCov (g t)) (g t)
        (fun z => (g t).inner z (gradientFun (g t) (u t) z)
          (gradientFun (g t) (u t) z) / u t z) x =
      -2 * u t x * normSq0S (g t) x 2
        (hessianSec (metricCov (g t)) (metricCov_smooth (g t))
          (fun y => Real.log (u t y))
          (by
            rw [← contMDiffOn_univ]
            exact hu.contMDiffOn.log (fun y _ => (hpos t ht y).ne')) x) +
      2 * u t x *
        (Q (vec2 (gradientFun (g t) (fun y => Real.log (u t y)) x)
             (gradientFun (g t) (fun y => Real.log (u t y)) x)) -
          metricRicciAt (g t) x
            (vec2 (gradientFun (g t) (fun y => Real.log (u t y)) x)
              (gradientFun (g t) (fun y => Real.log (u t y)) x))) -
      q x * ((g t).inner x (gradientFun (g t) (u t) x)
        (gradientFun (g t) (u t) x) / u t x) -
      2 * u t x * (g t).inner x (gradientFun (g t) q x)
        (gradientFun (g t) (fun y => Real.log (u t y)) x) := by
  have hid (r : ℝ) (hr : r ∈ U) (y : M) :
      (g r).inner y (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y) / u r y =
        u r y * (g r).inner y (gradientFun (g r) (fun z => Real.log (u r z)) y)
          (gradientFun (g r) (fun z => Real.log (u r z)) y) := by
    apply norm_gradient_sq_div_eq_mul_log (g r) _ (hpos r hr y).ne'
    exact ((hF.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hr, mem_univ y⟩)).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by norm_num)
  have hd : (fun r => (g r).inner x (gradientFun (g r) (u r) x)
      (gradientFun (g r) (u r) x) / u r x) =ᶠ[𝓝 t]
      (fun r => u r x * (g r).inner x
        (gradientFun (g r) (fun y => Real.log (u r y)) x)
        (gradientFun (g r) (fun y => Real.log (u r y)) x)) := by
    filter_upwards [hU.mem_nhds ht] with r hr
    exact hid r hr x
  rw [hd.deriv_eq, funext (hid t ht)]
  rw [hid t ht x]
  exact potential_log_information_evolution hU ht g hF hu q hq hpos x Q hg hheat

end RicciFlow.Analysis.Parabolic
