/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientCombinationError
import RicciFlow.Analysis.Heat.Evolving.GradientGram
import RicciFlow.Analysis.Heat.Evolving.MomentMeanCalibration

/-! # Calibrated gradient errors for finite combinations

The comparison constant is the actual base-band mean of the combined
gradient pairing. This is the exact Gram entry supplied by orthonormal
selection when the base band has length one.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Approximate constancy of every original gradient pairing controls
the error of any two finite combinations about their actual base-band
mean. The bound uses the two absolute coefficient sums, with no sign or
positive-definiteness assumption on the pairings or coefficients. -/
theorem integral_gradient_pairing_combination_mean_error_le
    {ι : Type*} [Fintype ι] {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b s d v w T ξ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsv : s ≤ v) (hvw : v < w) (hwd : w ≤ d)
    (hdT : d < T) (hTb : T ≤ b) (p : M) (u : ι → ℝ → M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u i))
      (Icc s d ×ˢ univ))
    (happrox : ∀ i j, ∃ q : ℝ, (∫ t in s..d, ∫ x,
      |(g t).inner x (gradientFun (g t) (u i t) x) (gradientFun (g t) (u j t) x) - q|
        ∂conjugateKernelMeasure g K T p t) ≤ ξ) (c e : ι → ℝ) :
    let F := fun t x => (g t).inner x
      (gradientFun (g t) (∑ i, c i • u i t) x)
      (gradientFun (g t) (∑ j, e j • u j t) x)
    let m := (∫ t in v..w, ∫ x, F t x ∂conjugateKernelMeasure g K T p t) / (w - v)
    (∫ t in s..d, ∫ x, |F t x - m| ∂conjugateKernelMeasure g K T p t) ≤
      (∑ i, |c i|) * (∑ j, |e j|) * (1 + (d - s) / (w - v)) * ξ := by
  classical
  dsimp only
  have hsd : s ≤ d := hsv.trans (hvw.le.trans hwd)
  let G := gradientGram g K T p v w u
  let Q := fun i j => G i j / (w - v)
  let P := fun i j t x => (g t).inner x
    (gradientFun (g t) (u i t) x) (gradientFun (g t) (u j t) x)
  have htime : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans (hdT.le.trans hTb)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hPc (i j : ι) : ContinuousOn (Function.uncurry (P i j)) (Icc s d ×ˢ univ) :=
    gradient_pairing_continuousOn_family g hmetric (u i) (u j) (hu i) (hu j)
  have hfactor : 0 ≤ 1 + (d - s) / (w - v) :=
    add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hsd) (sub_pos.mpr hvw).le)
  have hentry (i j : ι) :
      (∫ t in s..d, ∫ x, |P i j t x - Q i j| ∂conjugateKernelMeasure g K T p t) ≤
        (1 + (d - s) / (w - v)) * ξ := by
    obtain ⟨q, hq⟩ := happrox i j
    have hh := moving_integral_error_about_subband_mean_le hK hg has hsv hvw hwd hdT hTb
      p (P i j) (hPc i j) q
    exact hh.trans (mul_le_mul_of_nonneg_left hq hfactor)
  have hbound := integral_gradient_pairing_combination_error_le hK hg has hsd hdT hTb
    p u u hu hu c e Q
  have hbase := integral_gradient_pairing_sum_smul hK hg (has.trans hsv) hvw.le
    (hwd.trans_lt hdT) hTb p u
    (fun i => (hu i).mono (prod_mono (Icc_subset_Icc hsv hwd) Subset.rfl)) c e
  have hconst : (∑ i, ∑ j, c i * e j * Q i j) =
      (∫ t in v..w, ∫ x, (g t).inner x
        (gradientFun (g t) (∑ i, c i • u i t) x)
        (gradientFun (g t) (∑ j, e j • u j t) x)
          ∂conjugateKernelMeasure g K T p t) / (w - v) := by
    rw [hbase]
    simp only [Q, G, mul_div_assoc, Finset.sum_div]
  rw [hconst] at hbound
  apply hbound.trans
  calc
    _ ≤ ∑ i, ∑ j, |c i * e j| * ((1 + (d - s) / (w - v)) * ξ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hentry i j) (abs_nonneg _)
    _ = _ := by
      simp only [abs_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

end RicciFlow.Analysis.Heat.Evolving
