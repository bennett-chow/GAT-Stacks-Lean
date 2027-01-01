/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HeatGaussianMomentRecurrence

/-! # Quantitative propagation of Gaussian even-moment errors

The original-band recurrence for Bamler III `eq_yi_2m_bound` propagates
an actual later trace using bounds on the preceding moment error, diagonal
Gram second moment and coordinate 4m-th moment. These are the three
induction inputs; no estimate for the target earlier trace is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Three lower-order moment bounds propagate the actual later Gaussian
error to the earlier endpoint, with explicit coefficient and interval length.
Heat equations are only interior; both endpoints and coincident times are included. -/
theorem conjugate_heat_gaussian_moment_error_le_of_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T A B D : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d ≤ T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hheat : ∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun r => u r x)
      (sliceLaplacian g t (u t) x) t) (m : ℕ)
    (hprevious : ∀ t ∈ Ioo s d,
      |(∫ x, u t x ^ (2 * m) ∂conjugateKernelMeasure g K T p t) -
        (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) * (T - t) ^ m| ≤ A)
    (hgradient : ∀ t ∈ Ioo s d,
      (∫ x, (normGradSqFun (g t) (u t) x - 1) ^ 2 ∂conjugateKernelMeasure g K T p t) ≤ B)
    (hhigher : ∀ t ∈ Ioo s d,
      (∫ x, u t x ^ (4 * m) ∂conjugateKernelMeasure g K T p t) ≤ D) :
    |(∫ x, u s x ^ (2 * (m + 1)) ∂conjugateKernelMeasure g K T p s) -
      (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ) * (T - s) ^ (m + 1)| ≤
    |(∫ x, u d x ^ (2 * (m + 1)) ∂conjugateKernelMeasure g K T p d) -
      (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ) * (T - d) ^ (m + 1)| +
      (2 * m + 2 : ℝ) * (2 * m + 1) * (d - s) * (A + Real.sqrt B * Real.sqrt D) := by
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [sub_self, mul_zero, zero_mul, add_zero, le_refl]
  let F := fun t => (∫ x, u t x ^ (2 * (m + 1)) ∂conjugateKernelMeasure g K T p t) -
    (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ) * (T - t) ^ (m + 1)
  let C := (2 * m + 2 : ℝ) * (2 * m + 1)
  let L := C * (A + Real.sqrt B * Real.sqrt D)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT⟩
  have haT := has.trans_lt (hsd'.trans_le hdT)
  have hFc : ContinuousOn F (Icc s d) :=
    (hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _
      (hu.continuousOn.pow _)).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow _))
  have hui := hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hFd (t : ℝ) (ht : t ∈ Ioo s d) : HasDerivAt F (deriv F t) t :=
    (conjugate_heat_gaussian_moment_error_hasDerivAt hK hg has hdT hTb ht p u
      hui (hheat t ht) m).differentiableAt.hasDerivAt
  have hbound (t : ℝ) (ht : t ∈ Ioo s d) : |deriv F t| ≤ L := by
    apply (conjugate_heat_gaussian_moment_error_deriv_abs_le
      hK hg has hdT hTb ht p u hui (hheat t ht) m).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add (hprevious t ht)
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hgradient t ht))
      (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hhigher t ht)) (Real.sqrt_nonneg _))
  have hLi : IntegrableOn (fun _ : ℝ => L) (Icc s d) := continuousOn_const.integrableOn_Icc
  have hupper := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hsd hFc
    (fun t ht => (hFd t ht).hasDerivWithinAt) hLi
    (fun t ht => (le_abs_self _).trans (hbound t ht))
  have hlower := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hsd hFc.neg
    (fun t ht => (hFd t ht).neg.hasDerivWithinAt) hLi
    (fun t ht => (neg_le_abs _).trans (hbound t ht))
  simp only [intervalIntegral.integral_const, smul_eq_mul, Pi.neg_apply] at hupper hlower
  have hdiff : |F s - F d| ≤ L * (d - s) := abs_le.mpr
    ⟨by nlinarith only [hupper], by nlinarith only [hlower]⟩
  change |F s| ≤ |F d| + C * (d - s) * (A + Real.sqrt B * Real.sqrt D)
  have htri := abs_add_le (F s - F d) (F d)
  rw [sub_add_cancel] at htri
  dsimp only [L] at hdiff
  nlinarith only [htri, hdiff]

end RicciFlow.Analysis.Heat.Evolving
