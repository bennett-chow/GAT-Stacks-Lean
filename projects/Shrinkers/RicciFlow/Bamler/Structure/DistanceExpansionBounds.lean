/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionRegularity
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.RescaledDensityComparison

/-! # Pointwise bounds for the distance-expansion heat test -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- The scale-ratio and potential coefficient in the test's kernel bound. -/
def selfsimilarHeatTestConstant (n : ℕ) (A B : ℝ) : ℝ :=
  A ^ ((n : ℝ) / 2) * Real.exp ((A - 1) * B)

theorem selfsimilarHeatTestConstant_pos (n : ℕ) {A B : ℝ} (hA : 0 < A) :
    0 < selfsimilarHeatTestConstant n A B :=
  mul_pos (Real.rpow_pos_of_pos hA _) (Real.exp_pos _)

private theorem coefficient_ge {σ τ m A κ R v w : ℝ}
    (hm : 0 < m) (hσ : m ≤ σ) (hτ : 0 ≤ τ)
    (hA : τ / σ ≤ A) (hκ : 0 ≤ κ) (hR : -κ ≤ R) :
    -( |v| / m + (A / m) * |w| + κ * A ^ 2) ≤
      v / σ + τ * w / σ ^ 2 + τ ^ 2 * R / σ ^ 2 := by
  have hs : 0 < σ := hm.trans_le hσ
  have hr : 0 ≤ τ / σ := div_nonneg hτ hs.le
  have hA0 : 0 ≤ A := hr.trans hA
  have hi : 1 / σ ≤ 1 / m := one_div_le_one_div_of_le hm hσ
  have hv₀ := mul_le_mul_of_nonneg_right (neg_abs_le v) (one_div_nonneg.mpr hs.le)
  have hv₁ := mul_le_mul_of_nonneg_left hi (abs_nonneg v)
  have hw₀ := mul_le_mul_of_nonneg_right (neg_abs_le w)
    (mul_nonneg hr (one_div_nonneg.mpr hs.le))
  have hw₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul hA hi (one_div_nonneg.mpr hs.le) hA0) (abs_nonneg w)
  have hR₀ := mul_le_mul_of_nonneg_left hR (sq_nonneg (τ / σ))
  have hR₁ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hr hA0).mpr hA) hκ
  simp only [div_eq_mul_inv, one_mul] at hv₀ hv₁ hw₀ hw₁ hR₀ hR₁ ⊢
  rw [← inv_pow]
  nlinarith only [hv₀, hv₁, hw₀, hw₁, hR₀, hR₁]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The heat test is dominated by the actual first kernel with an explicit
dimensionless constant. No selfsimilarity or flow equation is assumed. -/
theorem selfsimilarHeatTest_le_kernel
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t T A B W : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t) (htT : t < T) (hTb : T ≤ b)
    (hst : s < t) (h₁ : 1 ≤ (T - t) / (t - s)) (hA : (T - t) / (t - s) ≤ A)
    (hB : 0 ≤ B) (hW : W ≤ 0) (p : M)
    (hf : ∀ x, -B ≤ kernelPotential g K t T p x) (x : M) :
    selfsimilarHeatTest g K T s p W t x ≤
      selfsimilarHeatTestConstant (Module.finrank ℝ E) A B * K p T x t := by
  have hh := perelmanDensity_rescaled_le (Module.finrank ℝ E)
    (sub_pos.mpr hst) (sub_pos.mpr htT) h₁ hA hB hW hf x
  have hd : perelmanDensity (Module.finrank ℝ E) (T - t) (kernelPotential g K t T p) =
      (fun y => K p T y t) := by
    rw [← perelmanPotential_eq_kernelPotential hK hat htT hTb p]
    exact density_potential _ _ (sub_pos.mpr htT) (hK.positive t T hat htT hTb p)
  rw [hd] at hh
  exact hh

variable [I.Boundaryless]

/-- A scalar lower bound and kernel domination give the uniform pointwise
heat-source lower bound in the two scalar soliton errors. -/
theorem selfsimilarHeatTest_heat_ge
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s t T A B W m κ : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (hm : 0 < m) (hmσ : m ≤ t - s)
    (h₁ : 1 ≤ (T - t) / (t - s)) (hA : (T - t) / (t - s) ≤ A)
    (hB : 0 ≤ B) (hW : W ≤ 0) (hκ : 0 ≤ κ) (p x : M)
    (hf : ∀ y, -B ≤ kernelPotential S.base.metric K t T p y)
    (hR : -κ ≤ metricScalarAt (S.base.metric t) x) :
    let f := kernelPotential S.base.metric K t T p
    let τ := T - t
    (-selfsimilarHeatTestConstant (Module.finrank ℝ E) A B *
      (|perelmanDifferentialBracket (S.base.metric t) τ f x - W| / m +
        (A / m) * |-τ * (normGradSqFun (S.base.metric t) f x + metricScalarAt (S.base.metric t) x) +
          f x - W| + κ * A ^ 2) * K p T x t ≤
      deriv (fun r => selfsimilarHeatTest S.base.metric K T s p W r x) t -
        sliceLaplacian S.base.metric t (selfsimilarHeatTest S.base.metric K T s p W t) x) := by
  have hst : s < t := sub_pos.mp (hm.trans_le hmσ)
  have hu := (selfsimilarHeatTest_pos S.base.metric K T s p W hst x).le
  have hdom := selfsimilarHeatTest_le_kernel hK ht.1.le ht.2 hTb hst h₁ hA hB hW p hf x
  have hA0 : 0 ≤ A := (zero_le_one.trans h₁).trans hA
  dsimp only
  rw [selfsimilarHeatTest_heat_eq S hS hflow hg hK ht hTb hst p x W]
  have hcoeff := coefficient_ge hm hmσ (sub_pos.mpr ht.2).le hA hκ hR
    (v := perelmanDifferentialBracket (S.base.metric t) (T - t)
      (kernelPotential S.base.metric K t T p) x - W)
    (w := -(T - t) * (normGradSqFun (S.base.metric t) (kernelPotential S.base.metric K t T p) x +
      metricScalarAt (S.base.metric t) x) + kernelPotential S.base.metric K t T p x - W)
  have hE : 0 ≤ |perelmanDifferentialBracket (S.base.metric t) (T - t)
      (kernelPotential S.base.metric K t T p) x - W| / m +
      (A / m) * |-(T - t) * (normGradSqFun (S.base.metric t)
        (kernelPotential S.base.metric K t T p) x + metricScalarAt (S.base.metric t) x) +
          kernelPotential S.base.metric K t T p x - W| + κ * A ^ 2 := by positivity
  have hfirst := mul_le_mul_of_nonpos_left hdom (neg_nonpos.mpr hE)
  have hsecond := mul_le_mul_of_nonneg_right hcoeff hu
  nlinarith only [hfirst, hsecond]

end RicciFlow.Bamler.Structure
