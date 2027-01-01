/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Davies.KernelSetPairing
import RicciFlow.Analysis.Heat.Evolving.KernelConnected
import RicciFlow.Geometry.Metric.Distance.TruncatedSetWeight
import RicciFlow.Geometry.Operator.Gradient.ReferenceLipschitzBound

/-! # Exact Davies exponent from the original reference-distance lower bound -/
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

/-- Optimizing the actual truncated distance weight gives the exact Davies
exponent for any nonnegative lower bound on the source-target reference distance.
The empty-source case is included, and no Ricci or curvature assumption is used. -/
theorem kernel_set_pairing_le_of_distance_lower_bound
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t Λ θ d : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (gbar : SmoothRiemannianMetric I M) (hΛ : 0 < Λ)
    (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) {A B : Set M}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : 0 ≤ d)
    (hsep : ∀ x ∈ B, ∀ y ∈ A, d ≤ (riemannianEDistOf gbar x y).toReal)
    (hmetric : ∀ r ∈ Ioo s t, ∀ x v, gbar.inner x v v ≤ Λ * (g r).inner x v v)
    (hvol : ∀ r ∈ Ioo s t, ∀ x, (1 / 2) * traceTimeDerivMetric I g r x ≤ θ) :
    (∫ x in B, ∫ y in A, K x t y s ∂sliceVolume g s ∂sliceVolume g t) ≤
      Real.sqrt ((sliceVolume g s).real A * (sliceVolume g t).real B) *
        Real.exp (θ * (t - s) / 2 - d ^ 2 / (4 * Λ * (t - s))) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAn
  · simp [Measure.real]
  let : PreconnectedSpace M := hK.preconnectedSpace (hs.trans_lt (hst.trans_le ht))
  let L : ℝ≥0 := ⟨d / (2 * Λ * (t - s)), div_nonneg hd (by positivity)⟩
  obtain ⟨ψ, _, hψA, hψB, hψLip, hψ⟩ :=
    RicciFlow.Geometry.Metric.exists_truncated_set_distance_weight gbar hAn hd L hsep
  have he := kernel_set_pairing_le_of_separating_weight hK hg hs hst ht hA hB hψ hψA
    (fun x hx => (hψB x hx).ge)
    (fun r hr => Eventually.of_forall fun x =>
      RicciFlow.Geometry.Operator.gradient_sq_le_of_reference_lipschitz
        gbar (g r) hΛ (hmetric r hr) hψLip x) hvol
  have halg : (Λ * (L : ℝ) ^ 2 + θ / 2) * (t - s) - (L : ℝ) * d =
      θ * (t - s) / 2 - d ^ 2 / (4 * Λ * (t - s)) := by
    change (Λ * (d / (2 * Λ * (t - s))) ^ 2 + θ / 2) * (t - s) -
      (d / (2 * Λ * (t - s))) * d = _
    field_simp [hΛ.ne', (sub_pos.mpr hst).ne']
    ring
  rw [halg] at he
  rw [Real.sqrt_mul (measureReal_nonneg)]
  nlinarith only [he]

end RicciFlow.Analysis.Heat.Evolving
