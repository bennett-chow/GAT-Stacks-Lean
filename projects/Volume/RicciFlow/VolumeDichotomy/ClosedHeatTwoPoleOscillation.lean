/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHeatGradientExcess
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz

/-! # Two-pole heat comparison with a local kernel bound

Only later poles in a ball slightly larger than the pair separation need a
density cap. The earlier slice integral is taken over the whole closed flow.
-/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A local cap on the actual two-point densities and the ordinary positive
gradient excess give a quantitative Lipschitz estimate for an evolved seed. -/
theorem closedHeat_two_pole_difference_of_ball_kernel_cap
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (φ : M → ℝ) (sφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (super : ∀ r ∈ Ioo s t, ∀ (y : M) (v : TangentSpace I y),
      -2 * ricciTensor (g r) y v v ≤ deriv (fun q => (g q).inner y v v) r)
    (x y : M) {r R C : ℝ} (hr : 0 ≤ r) (buffer : r < R)
    (near : riemannianEDistOf (g t) x y ≤ ENNReal.ofReal r) (hC : 0 ≤ C)
    (cap : ∀ z, riemannianEDistOf (g t) x z < ENNReal.ofReal R → ∀ w, K z t w s ≤ C) :
    let D := ∫ w, max (Real.sqrt (normGradSqFun (g s) φ w) - 1) 0 ∂sliceVolume g s
    |(∫ w, φ w ∂conjugateKernelMeasure g K t x s) - ∫ w, φ w ∂conjugateKernelMeasure g K t y s| ≤
      (1 + C * D) * r := by
  intro D
  let u := kernelEvolution g K s φ t
  have sm := hK.smoothInitial s ⟨has,hst.trans_le htb⟩ φ sφ
  have su : ContMDiff I 𝓘(ℝ) ∞ u := contMDiffOn_univ.mp
    (sm.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun z _ => ⟨⟨hst.le,htb⟩,mem_univ z⟩))
  have pos : 0 ≤ D := integral_nonneg fun _ => le_max_right _ _
  have der (z : M) (hz : riemannianEDistOf (g t) x z < ENNReal.ofReal R)
      (v : TangentSpace I z) : |(show ℝ from mfderiv I 𝓘(ℝ) u z v)| ≤
        (1 + C * D) * Real.sqrt ((g t).inner z v v) := by
    have length := closedHeat_gradient_excess_le_kernel_bound_mul_volume_integral hK hg
      has hst htb φ sφ super z (cap z hz)
    change |mvfderiv I u z v| ≤ _
    rw [← inner_gradientFun (g t)]
    apply (Riemannian.abs_inner_le_sqrt_mul_sqrt (g t) z _ _).trans
    exact mul_le_mul_of_nonneg_right length (Real.sqrt_nonneg _)
  rw [← hK.kernelEvolution_eq_integral has hst.le htb x,
    ← hK.kernelEvolution_eq_integral has hst.le htb y,abs_sub_comm]
  exact abs_sub_le_mul_of_mfderiv_bound_on_ball (g t) (su.of_le (by simp)) x
    (by positivity : 0 ≤ 1 + C * D) der hr buffer near

end RicciFlow.VolumeDichotomy
