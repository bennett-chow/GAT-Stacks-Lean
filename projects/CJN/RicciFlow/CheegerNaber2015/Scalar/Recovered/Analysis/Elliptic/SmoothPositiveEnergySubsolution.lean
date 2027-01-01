/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Calculus.SmoothPositiveProfileConvex
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LocalBochnerSubsolution

/-! Positive smooth energy excess with a potential independent of the small error. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smoothing the positive energy excess and adding delta gives a positive
subsolution with fixed potential, rather than a potential diverging as delta tends to zero. -/
theorem smooth_positive_energy_subsolution
    (g : SmoothRiemannianMetric I M) {e : M → ℝ} {U : Set M} (hU : IsOpen U)
    (he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e U) (he0 : ∀ x ∈ U, 0 ≤ e x)
    {ε δ κ A : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) (hδ : δ ≤ 1)
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hκδ : κ ≤ A * δ)
    (hΔ : ∀ x ∈ U, -κ * e x ≤ laplacian (LeviCivita g) g e x) :
    let f := fun x => δ + Real.smoothPositiveProfile ε (e x - 1)
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U ∧ (∀ x ∈ U, 0 < f x) ∧
      ∀ x ∈ U, -(2 * A) * f x ≤ laplacian (LeviCivita g) g f x := by
  let t := fun x => e x - 1
  let φ := Real.smoothPositiveProfile ε
  let f := fun x => δ + φ (t x)
  have hφ : ContDiff ℝ ∞ φ := Real.smoothPositiveProfile_contDiff ε
  have ht : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ t U := he.sub contMDiffOn_const
  have hφt : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => φ (t x)) U :=
    hφ.contMDiff.comp_contMDiffOn ht
  have hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U := contMDiffOn_const.add hφt
  have hδ0 : 0 < δ := hε.trans_le hεδ
  refine ⟨hf, fun x _ => add_pos_of_pos_of_nonneg hδ0
    (Real.smoothPositiveProfile_bounds hε _).1, ?_⟩
  intro x hx
  have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) t y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (ht.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hφdd : Differentiable ℝ (deriv φ) :=
    ((hφ.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).deriv' (n := 1)).differentiable (by simp)
  have hcomp := laplacian_comp_at (LeviCivita g) g (hφ.differentiable (by simp))
    (hφdd (t x)) hnear
    ((gradientFun_contMDiffAt g (ht.contMDiffAt (hU.mem_nhds hx))).mdifferentiableAt (by simp))
  have htΔ : laplacian (LeviCivita g) g t x = laplacian (LeviCivita g) g e x := by
    change laplacian (LeviCivita g) g (fun y => e y - 1) x = _
    rw [laplacian_sub_at (LeviCivita g) g (by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (he.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
      (Eventually.of_forall (fun _ => mdifferentiableAt_const))
      ((gradientFun_contMDiffAt g (he.contMDiffAt (hU.mem_nhds hx))).mdifferentiableAt (by simp))
      ((gradientFun_contMDiffAt g contMDiffAt_const).mdifferentiableAt (by simp)),
      laplacian_const, sub_zero]
  have hfΔ : laplacian (LeviCivita g) g f x =
      deriv φ (t x) * laplacian (LeviCivita g) g e x +
        deriv (deriv φ) (t x) * normGradSqFun g t x := by
    rw [show f = (fun y => δ + φ (t y)) from rfl, laplacian_add_const (LeviCivita g) g δ
      (by filter_upwards [hU.mem_nhds hx] with y hy
          exact (hφt.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
      ((gradientFun_contMDiffAt g (hφt.contMDiffAt (hU.mem_nhds hx))).mdifferentiableAt (by simp))]
    simpa only [htΔ, gradient_eq_gradFun, normGradSqFun_def] using hcomp
  obtain ⟨hd0, hd1⟩ := Real.smoothPositiveProfile_deriv_mem_Icc ε (t x)
  have hd2 := Real.smoothPositiveProfile_deriv2_nonneg hε (t x)
  have hφ0 := (Real.smoothPositiveProfile_bounds hε (t x)).1
  have herror := (abs_le.mp (Real.smoothPositiveProfile_error hε (t x))).1
  have heφ : e x ≤ φ (t x) + 1 + ε := by
    have hh := le_max_left (t x) 0
    dsimp only [t] at hh herror ⊢
    linarith only [hh, herror]
  have hmul := mul_le_mul_of_nonneg_left (hΔ x hx) hd0
  have hupper := mul_le_mul_of_nonneg_left hd1 (mul_nonneg hκ (he0 x hx))
  have hsecond := mul_nonneg hd2 (normGradSqFun_nonneg g t x)
  have hlow : -κ * e x ≤ laplacian (LeviCivita g) g f x := by
    rw [hfΔ]
    change 0 ≤ deriv (deriv φ) (t x) * normGradSqFun g t x at hsecond
    change deriv φ (t x) * (-κ * e x) ≤ deriv φ (t x) * _ at hmul
    change κ * e x * deriv φ (t x) ≤ κ * e x * 1 at hupper
    nlinarith only [hmul, hupper, hsecond]
  have hκe := mul_le_mul_of_nonneg_right hκδ (he0 x hx)
  have heA := mul_le_mul_of_nonneg_left heφ (mul_nonneg hA hδ0.le)
  have hφδ := mul_le_mul_of_nonneg_left hδ (mul_nonneg hA hφ0)
  have hεδA := mul_le_mul_of_nonneg_left (hεδ.trans hδ) (mul_nonneg hA hδ0.le)
  change A * φ (t x) * δ ≤ A * φ (t x) * 1 at hφδ
  have hAf0 : 0 ≤ A * φ (t x) := mul_nonneg hA hφ0
  change -(2 * A) * (δ + φ (t x)) ≤ laplacian (LeviCivita g) g f x
  nlinarith only [hlow, hκe, heA, hφδ, hεδA, hAf0]
end DifferentialGeometry
