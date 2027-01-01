/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.LocalEvolution
import RicciFlow.CheegerJiangNaber.Entropy.HessianEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Reduction of the local entropy differential inequality to the geometric
boundary estimate and the endpoint-zero integrability obligation. These two
analytic premises remain open; the reduction retains the actual energy. -/

noncomputable section
open Manifold MeasureTheory Set
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Once the actual boundary contribution has the required bound, the two
printed correction terms absorb it and the negative-Ricci contribution.
The conclusion controls the genuine nonnegative Hessian-defect energy. -/
theorem PositiveHeatKernel.localEntropy_deriv_le_hessianEnergy_of_boundary_bound
    (K : PositiveHeatKernel g) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ) (hφ0 : ∀ y, 0 ≤ φ y)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (C : ℝ) (x : M)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (hInt : IntervalIntegrable (fun s => 4 * s * ((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2 *
      localizedGradientEnergy g (Module.finrank ℝ E) K.density φ s x) volume 0 t)
    (hboundary : (∫ y, pointedEntropyDensity g (Module.finrank ℝ E) K.density t x y *
        laplacian (LeviCivita g) g φ y ∂kernelMeasure g K.density t x) ≤
      C * δ ^ 2 * Real.exp (-1 / (100 * δ ^ 2 * t))) :
    deriv (fun s => localPointedEntropy g (Module.finrank ℝ E) K.density φ δ C s x) t ≤
      -2 * t * localizedHessianDefectEnergy g (Module.finrank ℝ E) K.density φ t x := by
  have hd := K.localPointedEntropy_hasDerivAt hφ hc hδ ht C x hInt
  rw [hd.deriv]
  have hdis := K.integral_dissipation_lower_bound hφ hc hφ0 hRic ht x
  have hscaled := mul_le_mul_of_nonneg_left hdis (show 0 ≤ 2 * t by positivity)
  have hn : 1 ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hG := localizedGradientEnergy_nonneg g (Module.finrank ℝ E) K.density hφ0 t x
  have hnonneg : 0 ≤ t * (((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2 *
      localizedGradientEnergy g (Module.finrank ℝ E) K.density φ t x) :=
    mul_nonneg ht.le (mul_nonneg (mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg δ)) hG)
  nlinarith only [hboundary, hscaled, hnonneg]

/-- Local entropy is nonincreasing on the positive time interval once the
geometric boundary estimate and endpoint integrability hold throughout it.
This is a conditional reduction, not the outstanding geometric estimate. -/
theorem PositiveHeatKernel.localEntropy_antitoneOn_of_boundary_bound
    (K : PositiveHeatKernel g) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ) (hφ0 : ∀ y, 0 ≤ φ y)
    {δ T : ℝ} (hδ : 0 < δ) (C : ℝ) (x : M)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (hInt : ∀ t ∈ Ioc 0 T, IntervalIntegrable
      (fun s => 4 * s * ((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2 *
        localizedGradientEnergy g (Module.finrank ℝ E) K.density φ s x) volume 0 t)
    (hboundary : ∀ t ∈ Ioc 0 T,
      (∫ y, pointedEntropyDensity g (Module.finrank ℝ E) K.density t x y *
        laplacian (LeviCivita g) g φ y ∂kernelMeasure g K.density t x) ≤
          C * δ ^ 2 * Real.exp (-1 / (100 * δ ^ 2 * t))) :
    AntitoneOn (fun s => localPointedEntropy g (Module.finrank ℝ E) K.density φ δ C s x)
      (Ioc 0 T) := by
  have hdiff (t : ℝ) (ht : t ∈ Ioc 0 T) :=
    (K.localPointedEntropy_hasDerivAt hφ hc hδ ht.1 C x (hInt t ht)).differentiableAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 T)
    (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdiff t (interior_subset ht)).differentiableWithinAt)
  intro t ht
  have hmem : t ∈ Ioc 0 T := interior_subset ht
  have hineq := K.localEntropy_deriv_le_hessianEnergy_of_boundary_bound hφ hc hφ0 hδ
    hmem.1 C x hRic (hInt t hmem) (hboundary t hmem)
  exact hineq.trans (mul_nonpos_of_nonpos_of_nonneg
    (by nlinarith only [hmem.1])
    (localizedHessianDefectEnergy_nonneg g _ K.density hφ0 t x))

end CheegerJiangNaber
