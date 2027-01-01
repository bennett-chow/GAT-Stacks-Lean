/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.PowerGradientKato

/-! Positive-subsolution power energy. The scalar chain rule is the stationary
version of Chow et al., The Ricci Flow: Techniques and Applications III,
MSM163, chapter25.tex, equation notes_and_commentary:lbl1195. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exact power-energy coefficient for a positive local scalar subsolution. -/
theorem normGradSq_rpow_half_le_laplacian_rpow
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {x : M} (hx : x ∈ U) (hpos : 0 < f x) {p κ : ℝ} (hp : 1 ≤ p)
    (hΔ : -κ * f x ≤ laplacian (LeviCivita g) g f x) :
    (4 * (p - 1) / p) * normGradSqFun g (fun y => f y ^ (p / 2)) x ≤
      laplacian (LeviCivita g) g (fun y => f y ^ p) x + p * κ * f x ^ p := by
  have hp0 : 0 < p := by linarith
  have hfx := hf.contMDiffAt (hU.mem_nhds hx)
  have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) f y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hlap := laplacian_rpow_at (LeviCivita g) g p hnear hpos
    ((gradientFun_contMDiffAt g hfx).mdifferentiableAt (by simp))
  have hg := gradientFun_rpow g (p / 2) (hfx.mdifferentiableAt (by simp)) hpos
  have hgrad : normGradSqFun g (fun y => f y ^ (p / 2)) x =
      (p / 2) ^ 2 * f x ^ (p - 2) * normGradSqFun g f x := by
    simp only [normGradSqFun_def, ← gradient_eq_gradFun, hg]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have he : (f x ^ (p / 2 - 1)) ^ 2 = f x ^ (p - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      congr 1
      ring
    calc
      _ = (p / 2) ^ 2 * (f x ^ (p / 2 - 1)) ^ 2 *
          ((g.inner x) (gradientFun g f x)) (gradientFun g f x) := by ring
      _ = _ := by rw [he]
  have hpow : f x ^ (p - 1) * f x = f x ^ p := by
    calc
      _ = f x ^ (p - 1) * f x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = f x ^ ((p - 1) + 1) := (Real.rpow_add hpos _ _).symm
      _ = _ := by congr 1; ring
  have hb := mul_le_mul_of_nonneg_left hΔ
    (mul_nonneg hp0.le (Real.rpow_nonneg hpos.le (p - 1)))
  change laplacian (LeviCivita g) g (fun y => f y ^ p) x =
    (p * f x ^ (p - 1)) * laplacian (LeviCivita g) g f x +
      (p * (p - 1) * f x ^ (p - 2)) * normGradSqFun g f x at hlap
  rw [hgrad]
  have heq : (4 * (p - 1) / p) * ((p / 2) ^ 2 * f x ^ (p - 2) *
      normGradSqFun g f x) = p * (p - 1) * f x ^ (p - 2) * normGradSqFun g f x := by
    field_simp
    ring
  rw [heq, hlap]
  have heprod : p * f x ^ (p - 1) * (-κ * f x) = -p * κ * f x ^ p := by
    rw [← hpow]
    ring
  rw [heprod] at hb
  linarith only [hb]
end DifferentialGeometry
