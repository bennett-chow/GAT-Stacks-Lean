/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SlicePerelmanWeighted
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityFunctionals

/-! # Density-weighted test Laplacians and gradient energy

These are exact spatial identities on a compact boundaryless slice.
They require no heat equation or probability normalization.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Entropy
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Green symmetry transfers the test Laplacian to the actual normalized
potential of any positive smooth density. The test may be signed. -/
theorem integral_density_test_laplacian
    (g : SmoothRiemannianMetric I M) (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {ρ ψ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hpos : ∀ x, 0 < ρ x)
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    let f := perelmanPotential n τ ρ
    (∫ x, ρ x * laplacian (LeviCivita g) g ψ x ∂riemannianVolumeMeasure I M g) =
      ∫ x, ρ x * ψ x * (normGradSqFun g f x - laplacian (LeviCivita g) g f x)
        ∂riemannianVolumeMeasure I M g := by
  calc
    _ = ∫ x, ψ x * laplacian (LeviCivita g) g ρ x ∂riemannianVolumeMeasure I M g :=
      (integral_mul_laplacian_eq g hρ hψ).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      have hh := perelmanPotential_laplacian_density g hρ hpos hτ n x
      change ρ x * (laplacian (LeviCivita g) g (perelmanPotential n τ ρ) x -
        normGradSqFun g (perelmanPotential n τ ρ) x) =
          -laplacian (LeviCivita g) g ρ x at hh
      linear_combination ψ x * hh

/-- The weighted gradient energy of a smooth test is exactly expressed
using its square, its Laplacian, and the actual density potential. -/
theorem integral_density_gradient_sq_eq
    (g : SmoothRiemannianMetric I M) (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {ρ u : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hpos : ∀ x, 0 < ρ x)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    let f := perelmanPotential n τ ρ
    2 * (∫ x, ρ x * normGradSqFun g u x ∂riemannianVolumeMeasure I M g) =
      ∫ x, ρ x * (u x ^ 2 * (normGradSqFun g f x - laplacian (LeviCivita g) g f x) -
        2 * u x * laplacian (LeviCivita g) g u x) ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let f := perelmanPotential n τ ρ
  have hf := perelmanPotential_contMDiff n hτ hρ hpos
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hQ : Integrable (fun x => ρ x * normGradSqFun g u x) μ :=
    hi (hρ.continuous.mul (normGradSqFun_contMDiff g hu).continuous)
  have hU : Integrable (fun x => ρ x * u x * laplacian (LeviCivita g) g u x) μ :=
    hi ((hρ.continuous.mul hu.continuous).mul (contMDiff_laplacian_leviCivita g hu).continuous)
  have hF : Integrable (fun x => ρ x * u x ^ 2 *
      (normGradSqFun g f x - laplacian (LeviCivita g) g f x)) μ :=
    hi ((hρ.continuous.mul (hu.continuous.pow 2)).mul
      ((normGradSqFun_contMDiff g hf).continuous.sub
        (contMDiff_laplacian_leviCivita g hf).continuous))
  have hlap (x : M) : laplacian (LeviCivita g) g (fun y => u y ^ 2) x =
      2 * u x * laplacian (LeviCivita g) g u x + 2 * normGradSqFun g u x := by
    have hh := laplacian_mul_at (LeviCivita g) g (x := x)
      (Eventually.of_forall (hu.mdifferentiable (by simp)))
      (Eventually.of_forall (hu.mdifferentiable (by simp)))
      ((gradFun_contMDiff_total g hu).mdifferentiableAt (by simp))
      ((gradFun_contMDiff_total g hu).mdifferentiableAt (by simp))
    simp only [pow_two]
    rw [hh]
    change _ = 2 * u x * laplacian (LeviCivita g) g u x +
      2 * g.inner x (gradientFun g u x) (gradientFun g u x)
    ring
  have hgreen := integral_density_test_laplacian g n hτ hρ hpos (hu.pow 2)
  have hsum : 2 * (∫ x, ρ x * u x * laplacian (LeviCivita g) g u x ∂μ) +
      2 * (∫ x, ρ x * normGradSqFun g u x ∂μ) =
      ∫ x, ρ x * u x ^ 2 * (normGradSqFun g f x - laplacian (LeviCivita g) g f x) ∂μ := by
    calc
      _ = ∫ x, 2 * (ρ x * u x * laplacian (LeviCivita g) g u x) +
          2 * (ρ x * normGradSqFun g u x) ∂μ := by
        rw [integral_add (hU.const_mul 2) (hQ.const_mul 2), integral_const_mul, integral_const_mul]
      _ = ∫ x, ρ x * laplacian (LeviCivita g) g (fun y => u y ^ 2) x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hlap]
        ring
      _ = _ := hgreen
  calc
    _ = (∫ x, ρ x * u x ^ 2 * (normGradSqFun g f x - laplacian (LeviCivita g) g f x) ∂μ) -
        2 * (∫ x, ρ x * u x * laplacian (LeviCivita g) g u x ∂μ) := by
      linarith only [hsum]
    _ = _ := by
      rw [← integral_const_mul, ← integral_sub hF (hU.const_mul 2)]
      apply integral_congr_ae
      filter_upwards with x
      ring

end DifferentialGeometry.PDE.RicciFlow.Entropy
