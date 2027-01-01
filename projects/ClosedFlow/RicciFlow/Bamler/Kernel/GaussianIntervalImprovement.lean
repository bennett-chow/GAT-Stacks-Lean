/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.GaussianImprovement
import RicciFlow.Bamler.Kernel.GaussianImprovementConstants

/-!
# Simultaneous Gaussian improvement on a physical interval

The early trial holds up to the midpoint of one fixed interval. A single
dimensionless scalar deficit and one threshold then improve both the
centered bound and the product bound throughout that interval. Every
kernel, entropy and source distance retains the original reference `s`.

This is the conditional lemma `Lem_Gaussian_estimate` in Bamler I,
arXiv:2008.07093v3, in physical coordinates. The rough Gaussian seed and
the finite descent that removes its coefficient remain separate.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- An earlier Gaussian trial on the first half of a physical interval
improves to the simultaneous single-center and product bounds throughout
the interval, with the same threshold and coefficient for all terminal
points and times. Only an initial-slice scalar lower bound is required. -/
theorem kernel_gaussian_improvement_on_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t T ε Q κ Z : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htT : t ≤ T) (hTb : T ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (hε : 0 < ε) (hQ : 0 < Q) (hκ : 0 ≤ κ)
    (hdeficit : -Rmin * (T - s) ≤ κ)
    (hZ : gaussianImprovementThreshold (Module.finrank ℝ E) ε Q κ ≤ Z)
    (htrial : ∀ r ∈ Ioc s (s + (T - s) / 2), ∀ v w c : M,
      IsHnCenter S.family.metric K v r s c →
        K v r w s ≤ 2 * Z / (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-pointedNashEntropy S.family.metric K s r v) *
          Real.exp (-(riemannianEDistOf (S.family.metric s) c w).toReal ^ 2 /
            (Q * (r - s)))) (x : M) :
    (∀ z : M, IsHnCenter S.family.metric K x t s z → ∀ w : M,
      K x t w s ≤ Z * (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) z w).toReal ^ 2 /
          ((8 + ε) * (t - s)))) ∧
    (∀ w₁ w₂ : M, K x t w₁ s * K x t w₂ s ≤
      Z * (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-2 * pointedNashEntropy S.family.metric K s t x) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) w₁ w₂).toReal ^ 2 /
          ((8 + ε) * (t - s)))) := by
  let n := Module.finrank ℝ E
  let α := gaussianImprovementFactor n ε κ
  let θ := gaussianTimeParameter ε Q κ
  have hα := gaussianImprovementFactor_bounds n ε κ
  have hZpos : 0 < Z :=
    (zero_lt_one.trans (one_lt_gaussianImprovementThreshold hn hκ)).trans_le hZ
  have hΔ : 0 < t - s := sub_pos.mpr hst
  have hT : 0 < T - s := sub_pos.mpr (hst.trans_le htT)
  have ht := gaussianTimeParameter_bounds hε hQ hκ
  have hr : s + θ * (t - s) ∈ Ioc s (s + (T - s) / 2) := by
    constructor
    · have hp := mul_pos ht.1 hΔ
      linarith only [hp]
    · have hh := (mul_le_mul_of_nonneg_left (sub_le_sub_right htT s) ht.1.le).trans
        (mul_le_mul_of_nonneg_right ht.2.1 hT.le)
      linarith only [hh]
  have hdef := scalar_deficit_le_on_subinterval hκ hdeficit hΔ.le
    (sub_le_sub_right htT s)
  have hp (w₁ w₂ : M) :
      K x t w₁ s * K x t w₂ s ≤
        α * Z * (t - s) ^ (-(n : ℝ)) *
          Real.exp (-2 * pointedNashEntropy S.family.metric K s t x) *
          Real.exp (-(riemannianEDistOf (S.family.metric s) w₁ w₂).toReal ^ 2 /
            ((8 + ε / 2) * (t - s))) :=
    kernel_mul_le_gaussian_of_early_trial S hS hK hg hflow hcarrier has hst
      (htT.trans hTb) hn Rmin hR hε hQ hκ hα.1 hdef hZ
      (htrial _ hr) x w₁ w₂
  have hαZ : α * Z ≤ Z := by
    have hh := mul_le_mul_of_nonneg_right hα.2.1 hZpos.le
    change α * Z ≤ Z
    nlinarith only [hh, hZpos]
  constructor
  · intro z hz w
    have hflowt : Ioo a t ⊆ D.regular :=
      fun u hu => hflow ⟨hu.1, hu.2.trans_le (htT.trans hTb)⟩
    have hcarriert : Icc a t ⊆ D.carrier :=
      fun u hu => hcarrier ⟨hu.1, hu.2.trans (htT.trans hTb)⟩
    have hc := kernel_le_center_gaussian_of_product_bound S hS hK hg has hst
      (htT.trans hTb) hflowt hcarriert hn Rmin hR
      (by positivity : 0 < 8 + ε / 2) (by positivity : 0 < ε / 2)
      (mul_pos hα.1 hZpos).le hp hz w
    have hu : -κ ≤ Rmin * (t - s) := by linarith only [hdef]
    have hj := gaussianImprovementFactor_mul_coefficient_le n ε hu
    have hcoef : (α * Z) *
        gaussianProductToPointCoefficient n (Rmin * (t - s)) (ε / 2) ≤ Z := by
      have hh := mul_le_mul_of_nonneg_right hj hZpos.le
      change (α * Z) * _ ≤ Z
      nlinarith only [hh, hZpos]
    have hwidth : (8 + ε / 2) + ε / 2 = 8 + ε := by ring
    rw [hwidth] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hΔ.le _))
        (Real.exp_pos _).le) (Real.exp_pos _).le)
  · intro w₁ w₂
    have he : Real.exp (-(riemannianEDistOf (S.family.metric s) w₁ w₂).toReal ^ 2 /
        ((8 + ε / 2) * (t - s))) ≤
        Real.exp (-(riemannianEDistOf (S.family.metric s) w₁ w₂).toReal ^ 2 /
          ((8 + ε) * (t - s))) := by
      apply Real.exp_le_exp.mpr
      have hh := div_le_div_of_nonneg_left
        (sq_nonneg (riemannianEDistOf (S.family.metric s) w₁ w₂).toReal)
        (show 0 < (8 + ε / 2) * (t - s) by positivity)
        (mul_le_mul_of_nonneg_right (by linarith only [hε] : 8 + ε / 2 ≤ 8 + ε) hΔ.le)
      simpa only [neg_div] using neg_le_neg hh
    have hbase := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hαZ (Real.rpow_nonneg hΔ.le (-(n : ℝ))))
      (Real.exp_pos (-2 * pointedNashEntropy S.family.metric K s t x)).le
    exact (hp w₁ w₂).trans (mul_le_mul hbase he (Real.exp_pos _).le (by positivity))

end RicciFlow.Bamler.Entropy
