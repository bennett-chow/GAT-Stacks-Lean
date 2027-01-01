/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.Evolution
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBound

/-! The actual Hessian defect and dissipation, and the density-weighted local
heat equation. These are pointwise statements, before any spatial integration. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The tensor defect from the Euclidean heat-kernel Hessian. -/
def entropyHessianDefect (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) (t : ℝ) (x y : M) : Tensor0SSpace 2 I y :=
  hessTensorAt g (heatLogDensity n ρ t x) y - (1 / (2 * t)) • metricTensor0S g y

/-- The exact dissipation integrand, whose Ricci summand need not be positive. -/
def entropyDissipation (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) (t : ℝ) (x y : M) : ℝ :=
  normSq0S g y 2 (entropyHessianDefect g n ρ t x y) +
    ricciTensor g y (gradFun g (heatLogDensity n ρ t x) y)
      (gradFun g (heatLogDensity n ρ t x) y)

/-- Nonnegative Ricci curvature gives nonnegative pointwise dissipation. -/
theorem entropyDissipation_nonneg (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) (t : ℝ) (x y : M)
    (hRic : ∀ v : TangentSpace I y, 0 ≤ ricciTensor g y v v) :
    0 ≤ entropyDissipation g n ρ t x y :=
  add_nonneg (normSq0S_nonneg g y 2 _) (hRic _)

variable [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ E)] {g : SmoothRiemannianMetric I M}

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
/-- A lower Ricci bound gives exactly the permitted negative gradient-energy
contribution; it does not make the dissipation nonnegative. -/
theorem entropyDissipation_lower_bound (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) (t : ℝ) (x y : M) {κ : ℝ}
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g κ) :
    normSq0S g y 2 (entropyHessianDefect g n ρ t x y) +
      κ * normGradSqFun g (heatLogDensity n ρ t x) y ≤
        entropyDissipation g n ρ t x y :=
  add_le_add le_rfl (hRic y _)

/-- Pointwise entropy evolution in the unbundled energy API. -/
theorem PositiveHeatKernel.entropyDensity_hasDerivAt (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    let n := Module.finrank ℝ E
    let f := heatLogDensity n K.density t x
    let W := fun s => pointedEntropyDensity g n K.density s x
    HasDerivAt (fun s => W s y)
      (laplacian (LeviCivita g) g (W t) y -
        2 * g.inner y (gradFun g f y) (gradFun g (W t) y) -
        2 * t * entropyDissipation g n K.density t x y) t := by
  simpa only [entropyDissipation, entropyHessianDefect,
    hessTensorAt_eq_hessianSec g (K.heatLogDensity_smooth _ ht x)] using
    K.entropyDensity_evolution ht x y

/-- Multiplication by the genuine heat density cancels the logarithmic drift:
`∂ₜ(Wρ) = Δ(Wρ) - 2t Dρ`. No integration or decay assumption is hidden here. -/
theorem PositiveHeatKernel.entropyProduct_hasDerivAt (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    let n := Module.finrank ℝ E
    let W := fun s => pointedEntropyDensity g n K.density s x
    HasDerivAt (fun s => W s y * K.density s x y)
      (laplacian (LeviCivita g) g (fun z => W t z * K.density t x z) y -
        2 * t * entropyDissipation g n K.density t x y * K.density t x y) t := by
  let n := Module.finrank ℝ E
  let W := fun s => pointedEntropyDensity g n K.density s x
  have hW := K.entropyDensity_smooth n ht x
  have hρ := K.spatial_smooth t ht x
  have hprod := (K.entropyDensity_hasDerivAt ht x y).mul (K.heat_equation t ht x y)
  apply hprod.congr_deriv
  have hlap := laplacian_mul_at (LeviCivita g) g
    (Eventually.of_forall (hW.mdifferentiable (by simp)))
    (Eventually.of_forall (hρ.mdifferentiable (by simp)))
    (gradientFun_mdiffAt g hW y) (gradientFun_mdiffAt g hρ y)
  change _ = laplacian (LeviCivita g) g (fun z => W t z * K.density t x z) y - _
  rw [hlap, K.grad_heatLogDensity n ht x y,
    ← gradient_eq_gradFun g (fun z => Real.log (K.density t x z)) y,
    gradientFun_log g (hρ.mdifferentiable (by simp) y) (K.positive t ht x y)]
  simp only [map_neg, neg_apply, map_smul, smul_apply, smul_eq_mul]
  rw [g.symm y (gradientFun g (K.density t x) y) (gradFun g (W t) y)]
  simp only [gradient_eq_gradFun]
  field_simp [K.density_ne_zero ht x y]
  ring

end CheegerJiangNaber
