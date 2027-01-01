/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelTaylorEstimate
import RicciFlow.Geometry.Operator.ScalarPower
import Mathlib.Tactic.GCongr

/-!
# Fourth increment moments of smooth observables

Uniform Taylor bounds for the first four powers cancel both the constant
and first-order terms in the fourth increment moment. The resulting bound
uses the actual conjugate heat measure and is uniform in both times and
the source point on the fixed compact slab.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Topology Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving

private theorem integral_fourth_sub {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (a : ℝ)
    (h1 : Integrable f μ) (h2 : Integrable (fun y => f y ^ 2) μ)
    (h3 : Integrable (fun y => f y ^ 3) μ) (h4 : Integrable (fun y => f y ^ 4) μ) :
    (∫ y, (f y - a) ^ 4 ∂μ) =
      (∫ y, f y ^ 4 ∂μ) - 4 * a * (∫ y, f y ^ 3 ∂μ) +
        6 * a ^ 2 * (∫ y, f y ^ 2 ∂μ) - 4 * a ^ 3 * (∫ y, f y ∂μ) + a ^ 4 := by
  have he : (fun y => (f y - a) ^ 4) =
      fun y => f y ^ 4 - 4 * a * f y ^ 3 + 6 * a ^ 2 * f y ^ 2 - 4 * a ^ 3 * f y + a ^ 4 := by
    funext y
    ring
  erw [he, integral_add (((h4.sub (h3.const_mul (4 * a))).add (h2.const_mul (6 * a ^ 2))).sub
    (h1.const_mul (4 * a ^ 3))) (integrable_const (a ^ 4)),
    integral_sub ((h4.sub (h3.const_mul (4 * a))).add (h2.const_mul (6 * a ^ 2)))
      (h1.const_mul (4 * a ^ 3)),
    integral_add (h4.sub (h3.const_mul (4 * a))) (h2.const_mul (6 * a ^ 2)),
    integral_sub h4 (h3.const_mul (4 * a))]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]

private theorem fourth_error_bound {z A d1 d2 d3 d4 c1 c2 c3 c4 τ : ℝ}
    (hA : 0 ≤ A) (hz : ‖z‖ ≤ A)
    (h1 : ‖d1‖ ≤ c1 * τ ^ 2) (h2 : ‖d2‖ ≤ c2 * τ ^ 2)
    (h3 : ‖d3‖ ≤ c3 * τ ^ 2) (h4 : ‖d4‖ ≤ c4 * τ ^ 2) :
    d4 - 4 * z * d3 + 6 * z ^ 2 * d2 - 4 * z ^ 3 * d1 ≤
      (c4 + 4 * A * c3 + 6 * A ^ 2 * c2 + 4 * A ^ 3 * c1) * τ ^ 2 := by
  calc
    _ ≤ ‖d4 - 4 * z * d3 + 6 * z ^ 2 * d2 - 4 * z ^ 3 * d1‖ := le_abs_self _
    _ ≤ ‖d4‖ + ‖4 * z * d3‖ + ‖6 * z ^ 2 * d2‖ + ‖4 * z ^ 3 * d1‖ := by
      have ha := norm_sub_le d4 (4 * z * d3)
      have hb := norm_add_le (d4 - 4 * z * d3) (6 * z ^ 2 * d2)
      have hc := norm_sub_le (d4 - 4 * z * d3 + 6 * z ^ 2 * d2) (4 * z ^ 3 * d1)
      linarith only [ha, hb, hc]
    _ = ‖d4‖ + 4 * ‖z‖ * ‖d3‖ + 6 * ‖z‖ ^ 2 * ‖d2‖ + 4 * ‖z‖ ^ 3 * ‖d1‖ := by
      simp only [norm_mul, norm_pow, Real.norm_ofNat]
    _ ≤ c4 * τ ^ 2 + 4 * A * (c3 * τ ^ 2) + 6 * A ^ 2 * (c2 * τ ^ 2) +
        4 * A ^ 3 * (c1 * τ ^ 2) := by
      gcongr
    _ = _ := by ring

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every smooth scalar observable has a uniform fourth increment moment
of order `(t - s) ^ 2` under the actual conjugate heat probabilities. The constant
is chosen before both times and the source point; no curvature sign is needed. -/
theorem exists_uniform_kernel_fourth_increment_moment
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ∃ C ≥ 0, ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∀ x : M,
      (∫ y, ‖φ y - φ x‖ ^ 4 ∂conjugateKernelMeasure g K t x s) ≤ C * (t - s) ^ 2 := by
  obtain ⟨C1, hC1, h1⟩ := exists_uniform_kernelEvolution_taylor_bound hK hg hab
    (fun y => φ y ^ 1) (hφ.pow 1)
  obtain ⟨C2, hC2, h2⟩ := exists_uniform_kernelEvolution_taylor_bound hK hg hab
    (fun y => φ y ^ 2) (hφ.pow 2)
  obtain ⟨C3, hC3, h3⟩ := exists_uniform_kernelEvolution_taylor_bound hK hg hab
    (fun y => φ y ^ 3) (hφ.pow 3)
  obtain ⟨C4, hC4, h4⟩ := exists_uniform_kernelEvolution_taylor_bound hK hg hab
    (fun y => φ y ^ 4) (hφ.pow 4)
  obtain ⟨A0, hA0⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuous.continuousOn
  let A := max A0 0
  have hA : 0 ≤ A := le_max_right _ _
  have hAφ (x : M) : ‖φ x‖ ≤ A := (hA0 x (mem_univ _)).trans (le_max_left _ _)
  refine ⟨C4 + 4 * A * C3 + 6 * A ^ 2 * C2 + 4 * A ^ 3 * C1, by positivity, ?_⟩
  intro s t has hst htb x
  let μ := conjugateKernelMeasure g K t x s
  let : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate has hst htb x
  have hi (n : ℕ) : Integrable (fun y => φ y ^ n) μ :=
    (hφ.continuous.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi1 : Integrable φ μ := by simpa only [pow_one] using hi 1
  have he : (∫ y, ‖φ y - φ x‖ ^ 4 ∂μ) =
      kernelEvolution g K s (fun y => φ y ^ 4) t x -
        4 * φ x * kernelEvolution g K s (fun y => φ y ^ 3) t x +
        6 * (φ x) ^ 2 * kernelEvolution g K s (fun y => φ y ^ 2) t x -
        4 * (φ x) ^ 3 * kernelEvolution g K s (fun y => φ y ^ 1) t x + (φ x) ^ 4 := by
    simp_rw [hK.kernelEvolution_eq_integral has hst htb x]
    simp only [Real.norm_eq_abs, (show Even (4 : ℕ) by decide).pow_abs, pow_one]
    exact integral_fourth_sub μ φ (φ x) hi1 (hi 2) (hi 3) (hi 4)
  let D (n : ℕ) := kernelEvolution g K s (fun y => φ y ^ n) t x - (φ x) ^ n -
    (t - s) * sliceLaplacian g t (fun y => φ y ^ n) x
  have hL (n : ℕ) : sliceLaplacian g t (fun y => φ y ^ n) x =
      (n : ℝ) * (φ x) ^ (n - 1) * sliceLaplacian g t φ x +
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (φ x) ^ (n - 2) *
          (g t).inner x (gradientFun (g t) φ x) (gradientFun (g t) φ x) :=
    RicciFlow.Geometry.Operator.laplacian_pow (LeviCivita (g t)) (g t)
      (hφ.of_le (by simp)) n x
  have heD : (∫ y, ‖φ y - φ x‖ ^ 4 ∂μ) =
      D 4 - 4 * φ x * D 3 + 6 * (φ x) ^ 2 * D 2 - 4 * (φ x) ^ 3 * D 1 := by
    rw [he]
    dsimp only [D]
    rw [hL 4, hL 3, hL 2, hL 1]
    norm_num
    ring
  rw [show (∫ y, ‖φ y - φ x‖ ^ 4 ∂conjugateKernelMeasure g K t x s) =
    (∫ y, ‖φ y - φ x‖ ^ 4 ∂μ) from rfl, heD]
  exact fourth_error_bound hA (hAφ x) (h1 s t has hst htb x) (h2 s t has hst htb x)
    (h3 s t has hst htb x) (h4 s t has hst htb x)

end RicciFlow.Analysis.Heat.Evolving
