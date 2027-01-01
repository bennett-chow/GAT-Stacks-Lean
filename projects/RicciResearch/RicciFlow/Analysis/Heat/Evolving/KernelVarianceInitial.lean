/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelEarlierGenerator

/-! # The short-time variance of a smooth test under the actual heat measure -/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Dividing heat-measure variance by twice the time gap gives the terminal
squared gradient norm in the diagonal limit. No curvature-sign condition is used. -/
theorem IsEvolvingHeatKernel.tendsto_variance_div_time
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hat : a < t) (htb : t ≤ b) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (x : M) :
    Tendsto (fun s => ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) /
      (2 * (t-s))) (𝓝[Ico a t] t)
      (𝓝 ((g t).inner x (gradientFun (g t) φ x) (gradientFun (g t) φ x))) := by
  let V : ℝ → ℝ := fun s => kernelEvolution g K s (fun y => (φ y)^2) t x -
    (kernelEvolution g K s φ t x)^2
  let e := (g t).inner x (gradientFun (g t) φ x) (gradientFun (g t) φ x)
  have hVt : V t = 0 := by simp only [V, kernelEvolution_self, sub_self]
  have hd := (hK.hasDerivWithinAt_earlier_diagonal hg hat htb (fun y => (φ y)^2)
    (hφ.pow 2) x).sub ((hK.hasDerivWithinAt_earlier_diagonal hg hat htb φ hφ x).pow 2)
  have hlap : (1/2 : ℝ) * sliceLaplacian g t (fun y => (φ y)^2) x =
      φ x * sliceLaplacian g t φ x + e := by
    simpa only [pow_two, sliceLaplacian, e] using
      half_laplacian_mul_self (LeviCivita (g t)) (g t)
        (fun y => hφ.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))
        ((gradientFun_smooth (g t) hφ).mdifferentiableAt (by simp))
        (scalar_mul_grad_mdiffAt (g t) (fun y => hφ.mdifferentiableAt (by simp))
          (fun y => (gradientFun_smooth (g t) hφ).mdifferentiableAt (by simp)))
  have hdV : HasDerivWithinAt V (-2 * e) (Iic t) t := by
    convert hd using 1
    simp only [kernelEvolution_self, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linarith
  have hlim := ((hasDerivWithinAt_iff_tendsto_slope' (notMem_Iio.mpr le_rfl)).mp
    (hdV.mono Iio_subset_Iic_self)).div_const (-2)
  have hlim' : Tendsto (fun s => V s / (s-t) / (-2)) (𝓝[<] t) (𝓝 e) := by
    simpa only [slope_def_field, hVt, sub_zero, mul_div_cancel_left₀ e (by norm_num : (-2 : ℝ) ≠ 0)]
      using hlim
  apply (hlim'.mono_left (nhdsWithin_mono t Ico_subset_Iio_self)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hv : ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) = V s := by
    let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
      hK.isProbabilityMeasure_conjugate hs.1 hs.2.le htb x
    have hp : MemLp φ 2 (conjugateKernelMeasure g K t x s) :=
      hφ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [ProbabilityTheory.variance_eq_sub hp]
    simp only [V, hK.kernelEvolution_eq_integral hs.1 hs.2.le htb]
    rfl
  rw [hv]
  have hst : s-t ≠ 0 := sub_ne_zero.mpr hs.2.ne
  have hts : t-s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
  field_simp
  ring

end RicciFlow.Analysis.Heat.Evolving
