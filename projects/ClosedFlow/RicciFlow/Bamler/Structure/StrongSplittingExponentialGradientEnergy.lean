/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingWeightedGradientMoments
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction

/-! # Uniform exponential coordinate-gradient energy on original bands -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exponentially weighted coordinate-gradient energy is integrable with
its quadratic radius factor on every original target band. The original
carrier and regular interior suffice, in every tangent dimension. -/
theorem IsStrongSplittingMap.gradient_exp_time_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ (min ε (1 / 4)) ^ 2 / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / 4)) (i : Fin k) :
    let F := fun t => ∫ x, normGradSqFun (S.base.metric t) (y i t) x *
      Real.exp (α * kernelPotential S.base.metric K t T z x)
        ∂conjugateKernelMeasure S.base.metric K T z t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        (2 * Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ))) / ε) * r ^ 2 := by
  let η := min ε (1 / 4 : ℝ)
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let W := fun t x => normGradSqFun (g t) (y i t) x *
    Real.exp (α * kernelPotential g K t T z x)
  let F := fun t => ∫ x, W t x ∂ν t
  let C := Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ)))
  have hη0 : 0 < η := lt_min hε.1 (by norm_num)
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η < 1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδη : δ ≤ η := by linarith only [hsmall, hηsq, hη0]
  have hδε := hδη.trans hηε
  have hδ1 := hδε.trans_lt hε.2
  have horderδ := splitting_time_order (T := T) hδ hδ1 hr
  have hK' := hK.restrict hg ha (horderδ.1.trans horderδ.2) hTb
  have hg' := hg.mono ha hTb
  have hfour : (4 : ℝ) ≤ η⁻¹ := by
    simpa using inv_anti₀ hη0 (min_le_right ε (1 / 4))
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans horder.2.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hQ := contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric
    ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb z).mono
    (prod_mono (show Icc s d ⊆ Ico a T from
      fun t ht => ⟨(htime ht).1, ht.2.trans_lt horder.2⟩) Subset.rfl)
  have hW : ContinuousOn (Function.uncurry W) (Icc s d ×ˢ univ) :=
    hQ.continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf.continuousOn))
  have hFc := hK.continuousOn_conjugate_moving_integral hg
    ((ha.trans hstart).trans_lt (horder.1.trans horder.2)) hTb z htime W hW
  have hFi := hFc.intervalIntegrable_of_Icc (μ := volume) horder.1.le
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ 2 * C := by
    have htη : t ∈ Icc (splittingStart T η r) (splittingEnd T η r) :=
      (Icc_subset_Icc
        (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hη0 hηε) (sq_nonneg r)) T)
        (sub_le_sub_left (mul_le_mul_of_nonneg_right hηε (sq_nonneg r)) T)) ht
    have hh := hy.gradient_energy_exp_moment_le_on_epsilon_band hS hK' hg' le_rfl le_rfl
      hflow hcarrier hδ ⟨hη0, hη1⟩ hsmall hr htη (m := 1) (by omega)
      (by simpa only [Nat.cast_one, mul_one] using hfour) hα i
    simp only [pow_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ1]) (Real.sqrt_nonneg _))
  refine ⟨hFc.integrableOn_Icc, ?_⟩
  calc
    _ ≤ ∫ _t in s..d, 2 * C :=
      intervalIntegral.integral_mono_on horder.1.le hFi intervalIntegrable_const hpoint
    _ = (d - s) * (2 * C) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (r ^ 2 / ε) * (2 * C) := by
      apply mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      dsimp only [s, d, splittingStart, splittingEnd]
      rw [div_eq_mul_inv]
      nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
    _ = _ := by ring

end RicciFlow.Bamler.Structure
