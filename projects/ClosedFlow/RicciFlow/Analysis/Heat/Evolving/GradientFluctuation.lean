/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Poincare
import RicciFlow.Geometry.Operator.Hessian.Kato
import RicciFlow.MeasureTheory.Integral.SquareFluctuation

/-! # Hessian control of gradient-square fluctuation

The kernel L2 Poincare inequality applied to a regularized gradient length
gives the spatial fluctuation estimate needed for Bamler III's
`Lem_nabu_almost_constant`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Spatial gradient-square fluctuation under the actual conjugate kernel
measure is bounded by the Hessian energy and gradient energy. This holds
for any smooth test function and a super-Ricci metric family. -/
theorem integral_gradient_sq_fluctuation_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T ε : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hε : 0 < ε)
    (hSR : ∀ t ∈ Ioo s T, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g t) y V V ≤ deriv (fun t' => (g t').inner y V V) t) (p : M) :
    let ν := conjugateKernelMeasure g K T p s
    let q := normGradSqFun (g s) u
    (∫ x, |q x - ∫ y, q y ∂ν| ∂ν) ≤
      4 * Real.sqrt (2 * (T - s) * ∫ x, normSq0S (g s) x 2 (hessTensorAt (g s) u x) ∂ν) *
        Real.sqrt ((∫ x, q x ∂ν) + ε) := by
  let ν := conjugateKernelMeasure g K T p s
  let q := normGradSqFun (g s) u
  let f := fun x => Real.sqrt (q x + ε)
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hsT.le hTb p
  have hq : Continuous q := (normGradSqFun_contMDiff (g s) hu).continuous
  have hqi : Integrable q ν :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := sqrt_normGradSq_add_const_contMDiff (g s) hu hε
  have hfl : MemLp f 2 ν :=
    hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfsq (x : M) : f x ^ 2 = q x + ε := Real.sq_sqrt
    (add_nonneg (normGradSqFun_nonneg (g s) u x) hε.le)
  have hfi : (∫ x, f x ^ 2 ∂ν) = (∫ x, q x ∂ν) + ε := by
    simp only [hfsq]
    rw [integral_add hqi (integrable_const ε)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hp := (kernelEvolution_two_poincare hK hg has hsT hTb f hf hSR p).2
  change ProbabilityTheory.variance f ν ≤ 2 * (T - s) * ∫ x, normGradSqFun (g s) f x ∂ν at hp
  have hhi : Integrable (fun x => normSq0S (g s) x 2 (hessTensorAt (g s) u x)) ν :=
    (normSq_hessTensorAt_contMDiff (g s) hu).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable (normGradSqFun (g s) f) ν :=
    (normGradSqFun_contMDiff (g s) hf).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv : ProbabilityTheory.variance f ν ≤
      2 * (T - s) * ∫ x, normSq0S (g s) x 2 (hessTensorAt (g s) u x) ∂ν := by
    apply hp.trans
    exact mul_le_mul_of_nonneg_left
      (integral_mono hgi hhi
        (fun x => normGradSq_sqrt_normGradSq_add_const_le_hessian (g s) hu hε x))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hsT.le))
  have hh := integral_abs_sq_sub_mean_le_four_sqrt_variance hfl
  rw [hfi] at hh
  simp only [hfsq, add_sub_add_right_eq_sub] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) (by norm_num)) (Real.sqrt_nonneg _))

/-- Removing the positive regularization gives a bound solely in terms
of the actual Hessian and gradient energies, including vanishing energy. -/
theorem integral_gradient_sq_fluctuation_le_sqrt_energies
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hSR : ∀ t ∈ Ioo s T, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g t) y V V ≤ deriv (fun t' => (g t').inner y V V) t) (p : M) :
    let ν := conjugateKernelMeasure g K T p s
    let q := normGradSqFun (g s) u
    (∫ x, |q x - ∫ y, q y ∂ν| ∂ν) ≤
      4 * Real.sqrt (2 * (T - s) * ∫ x, normSq0S (g s) x 2 (hessTensorAt (g s) u x) ∂ν) *
        Real.sqrt (∫ x, q x ∂ν) := by
  let ν := conjugateKernelMeasure g K T p s
  let Q := ∫ x, normGradSqFun (g s) u x ∂ν
  let C := 4 * Real.sqrt (2 * (T - s) * ∫ x,
    normSq0S (g s) x 2 (hessTensorAt (g s) u x) ∂ν)
  have hc : Continuous (fun ε : ℝ => C * Real.sqrt (Q + ε)) :=
    continuous_const.mul ((continuous_const.add continuous_id).sqrt)
  have hlim : Tendsto (fun ε : ℝ => C * Real.sqrt (Q + ε)) (𝓝[>] 0)
      (𝓝 (C * Real.sqrt Q)) := by
    simpa only [add_zero] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact integral_gradient_sq_fluctuation_le hK hg has hsT hTb hu hε hSR p

end RicciFlow.Analysis.Heat.Evolving
