/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Davies.DistanceSetPairing

/-! # The original evolving Davies measurable-set estimate and weighted L2 bound -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The weighted L2 norm estimate uses the actual source and target slice
measures and the original integral propagator. A reference-distance Lipschitz
weight needs no spatial smoothness, and the initial datum is arbitrary L2. -/
theorem kernel_weighted_L2_le_of_reference_lipschitz
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t Λ θ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (gbar : SmoothRiemannianMetric I M) (hΛ : 0 < Λ)
    (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) {φ ψ : M → ℝ} {L : ℝ≥0}
    (hφ : MemLp φ 2 (sliceVolume g s))
    (hψ : ∀ x y, edist (ψ x) (ψ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf gbar x y)
    (hmetric : ∀ r ∈ Ioo s t, ∀ x v, gbar.inner x v v ≤ Λ * (g r).inner x v v)
    (hvol : ∀ r ∈ Ioo s t, ∀ x, (1 / 2) * traceTimeDerivMetric I g r x ≤ θ) :
    Real.sqrt (∫ x, Real.exp (2 * ψ x) * kernelEvolution g K s φ t x ^ 2 ∂sliceVolume g t) ≤
      Real.exp ((Λ * (L : ℝ) ^ 2 + θ / 2) * (t - s)) *
        Real.sqrt (∫ x, Real.exp (2 * ψ x) * φ x ^ 2 ∂sliceVolume g s) := by
  have he := kernelEvolution_exponential_energy_le_of_memLp hK hg hs hst ht hφ
    (Integration.Measure.locallyLipschitzOn_chart_of_distance_bound gbar hψ)
    (fun r hr => Eventually.of_forall fun x =>
      RicciFlow.Geometry.Operator.gradient_sq_le_of_reference_lipschitz
        gbar (g r) hΛ (hmetric r hr) hψ x) hvol
  have hh := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half] at hh
  have halg : ((2 * (Λ * (L : ℝ) ^ 2) + θ) * (t - s)) / 2 =
      (Λ * (L : ℝ) ^ 2 + θ / 2) * (t - s) := by ring
  rwa [halg] at hh

/-- The exact original Davies estimate for arbitrary measurable sets, including
empty sets. Their separation is the infimum of the original reference
Riemannian extended distances, converted to a real number. Strict positivity
of the supplied original kernel already forces preconnectedness; no extra
connectedness, curvature or Ricci hypothesis is imposed. -/
theorem kernel_davies_gaffney
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t Λ θ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (gbar : SmoothRiemannianMetric I M) (hΛ : 0 < Λ)
    (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) {A B : Set M}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hmetric : ∀ r ∈ Ioo s t, ∀ x v, gbar.inner x v v ≤ Λ * (g r).inner x v v)
    (hvol : ∀ r ∈ Ioo s t, ∀ x, (1 / 2) * traceTimeDerivMetric I g r x ≤ θ) :
    (∫ x in B, ∫ y in A, K x t y s ∂sliceVolume g s ∂sliceVolume g t) ≤
      Real.sqrt ((sliceVolume g s).real A * (sliceVolume g t).real B) *
        Real.exp (θ * (t - s) / 2 -
          (⨅ x ∈ A, ⨅ y ∈ B, riemannianEDistOf gbar x y).toReal ^ 2 /
            (4 * Λ * (t - s))) := by
  let : PreconnectedSpace M := hK.preconnectedSpace (hs.trans_lt (hst.trans_le ht))
  apply kernel_set_pairing_le_of_distance_lower_bound hK hg gbar hΛ hs hst ht hA hB
    ENNReal.toReal_nonneg _ hmetric hvol
  intro x hx y hy
  apply ENNReal.toReal_mono (riemannianEDistOf_ne_top
    gbar x y)
  rw [riemannianEDistOf_comm gbar x y]
  exact iInf_le_of_le y (iInf_le_of_le hy (iInf_le_of_le x (iInf_le_of_le hx le_rfl)))

end RicciFlow.Analysis.Heat.Evolving
