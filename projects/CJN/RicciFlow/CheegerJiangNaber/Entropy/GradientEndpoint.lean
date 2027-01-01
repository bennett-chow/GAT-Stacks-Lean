/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.LogEntropyBounds
import RicciFlow.Analysis.Integration.LogEndpoint
import RicciFlow.CheegerJiangNaber.Entropy.SpatialIntegrability

/-! Actual endpoint-zero Fisher integrability from a local polynomial heat
density bound. No integrability hypothesis is hidden in the real integral. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
open RicciFlow.Analysis RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Polynomial upper growth on the two compact test supports suffices for the
weighted Fisher information to be integrable from zero. -/
theorem PositiveHeatKernel.weightedGradientEnergy_intervalIntegrable
    (K : PositiveHeatKernel g) (n : ℕ) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ) (hφ0 : ∀ y, 0 ≤ φ y)
    {A p T : ℝ} (hA : 0 < A) (hp : 0 ≤ p) (hT : 0 < T) (x : M)
    (hub : ∀ t ∈ Ioc 0 T, ∀ y ∈ Function.support φ ∪
      Function.support (laplacian (LeviCivita g) g φ), K.density t x y ≤ A * t ^ (-p)) :
    IntervalIntegrable (fun t => t * localizedGradientEnergy g n K.density φ t x)
      volume 0 T := by
  let ψ := laplacian (LeviCivita g) g φ
  have hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ := by
    have he : ψ = ΔG g ⟨φ, hφ⟩ := funext (laplacian_levi_eq g hφ)
    rw [he]
    exact Δ_g_contMDiff g ⟨φ, hφ⟩
  have hcψ : HasCompactSupport ψ := laplacian_hasCompactSupport g hφ hc
  let H := fun t => cutoffLogEntropy g K.density φ t x
  let B := fun t => cutoffLogEntropy g K.density ψ t x
  have hH : ContinuousOn H (Ioi 0) := fun t ht =>
    (K.cutoffLogEntropy_hasDerivAt n hφ hc ht x).continuousAt.continuousWithinAt
  have hB : ContinuousOn B (Ioi 0) := fun t ht =>
    (K.cutoffLogEntropy_hasDerivAt n hψ hcψ ht x).continuousAt.continuousWithinAt
  obtain ⟨Dφ, hDφ⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨Dψ, hDψ⟩ := hcψ.exists_bound_of_continuous hψ.continuous
  have hφbound (y : M) : |φ y| ≤ max Dφ 0 :=
    (show |φ y| ≤ Dφ by simpa only [Real.norm_eq_abs] using hDφ y).trans
      (le_max_left _ _)
  have hψbound (y : M) : |ψ y| ≤ max Dψ 0 :=
    (show |ψ y| ≤ Dψ by simpa only [Real.norm_eq_abs] using hDψ y).trans
      (le_max_left _ _)
  have hHb (t : ℝ) (ht : t ∈ Ioc 0 T) :=
    K.abs_cutoffLogEntropy_le_of_polynomial_upper hφ.continuous hc
      (le_max_right Dφ 0) hA hp ht.1 x hφbound
      (fun y hy => hub t ht y (Or.inl hy))
  have hBb (t : ℝ) (ht : t ∈ Ioc 0 T) :=
    K.abs_cutoffLogEntropy_le_of_polynomial_upper hψ.continuous hcψ
      (le_max_right Dψ 0) hA hp ht.1 x hψbound
      (fun y hy => hub t ht y (Or.inr hy))
  exact weighted_energy_intervalIntegrable_of_identity hT hH hB
    (intervalIntegrable_of_log_bound hT hH hHb)
    (intervalIntegrable_of_log_bound hT hB hBb)
    (continuousOn_mul_self_of_log_bound hT hH hHb)
    (fun t ht => K.cutoffLogEntropy_hasDerivAt n hφ hc ht.1 x)
    (fun t _ht => localizedGradientEnergy_nonneg g n K.density hφ0 t x)

/-- The exact correction in Definition 4.20 is integrable at zero, under the
same local upper density estimate. -/
theorem PositiveHeatKernel.gradientCorrection_intervalIntegrable
    (K : PositiveHeatKernel g) (n : ℕ) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ) (hφ0 : ∀ y, 0 ≤ φ y)
    {A p T : ℝ} (hA : 0 < A) (hp : 0 ≤ p) (hT : 0 < T) (δ : ℝ) (x : M)
    (hub : ∀ t ∈ Ioc 0 T, ∀ y ∈ Function.support φ ∪
      Function.support (laplacian (LeviCivita g) g φ), K.density t x y ≤ A * t ^ (-p)) :
    IntervalIntegrable (fun t => 4 * t * ((n : ℝ) - 1) * δ ^ 2 *
      localizedGradientEnergy g n K.density φ t x) volume 0 T := by
  convert (K.weightedGradientEnergy_intervalIntegrable n hφ hc hφ0 hA hp hT x hub).const_mul
    (4 * ((n : ℝ) - 1) * δ ^ 2) using 1
  ext t
  ring

end CheegerJiangNaber
