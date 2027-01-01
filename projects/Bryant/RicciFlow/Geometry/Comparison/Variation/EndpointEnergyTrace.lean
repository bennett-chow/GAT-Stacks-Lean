/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Variation.EndpointIndex
import RicciFlow.Geometry.Comparison.Variation.EndpointSecondVariation

/-!
# Actual coordinate energy trace

The exact Ricci cancellation applies to actual second derivatives of the
constructed simultaneous endpoint family. Manifold endpoint coordinates and
the geometric Laplacian are still separate obligations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Exact coordinate energy second-derivative trace before changing to manifold endpoints. -/
theorem sum_secondDeriv_endpointEnergy
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (e : Fin (Module.finrank ℝ E - 1 + 1) → (r : ℝ) → TangentSpace I (γ r))
    (he : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r => (⟨γ r, e i r⟩ : TangentBundle I M)))
    {L : ℝ} (hL : 0 < L) (hgeo : IsGeodesicOn g γ (Icc 0 L))
    (hp : ∀ i r, r ∈ Icc 0 L → covDerivAlong g γ (e i) r = 0)
    (hON : ∀ r ∈ Icc 0 L, ∀ i j,
      g.inner (γ r) (e i r) (e j r) = if i = j then 1 else 0)
    (hvel : ∀ r ∈ Icc 0 L, e 0 r = mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) :
    L * (∑ i, (deriv (deriv (fun s : ℝ => curveEnergy g
        (fun r => endpointExpVariation g L e (s • Pi.single i 1) 0 r) 0 L)) 0 +
      deriv (deriv (fun s : ℝ => curveEnergy g
        (fun r => endpointExpVariation g L e 0 (s • Pi.single i 1) r) 0 L)) 0)) =
      4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2 -
        2 * L * ∫ r in (0 : ℝ)..L, ricciTensor g (γ r)
          (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) := by
  let A := fun i => indexForm g γ 0 L
    (fun r => initialEndpointWeight L i r • e i r)
    (fun r => initialEndpointWeight L i r • e i r)
  let B := fun i => indexForm g γ 0 L
    (fun r => terminalEndpointWeight L i r • e i r)
    (fun r => terminalEndpointWeight L i r • e i r)
  have ha (i) : deriv (deriv (fun s : ℝ => curveEnergy g
      (fun r => endpointExpVariation g L e (s • Pi.single i 1) 0 r) 0 L)) 0 = 2 * A i := by
    have h := (secondVariation_endpointExpVariation g hg γ hγ e he hL hgeo (Pi.single i 1) 0).deriv
    have hV : endpointInterpolationField L e (Pi.single i 1) 0 =
        (fun r => initialEndpointWeight L i r • e i r) := by
      funext r
      simp only [endpointInterpolationField_single_initial, mul_one]
    rw [hV] at h
    simpa only [smul_zero] using h
  have hb (i) : deriv (deriv (fun s : ℝ => curveEnergy g
      (fun r => endpointExpVariation g L e 0 (s • Pi.single i 1) r) 0 L)) 0 = 2 * B i := by
    have h := (secondVariation_endpointExpVariation g hg γ hγ e he hL hgeo 0 (Pi.single i 1)).deriv
    have hV : endpointInterpolationField L e 0 (Pi.single i 1) =
        (fun r => terminalEndpointWeight L i r • e i r) := by
      funext r
      simp only [endpointInterpolationField_single_terminal, mul_one]
    rw [hV] at h
    simpa only [smul_zero] using h
  simp_rw [ha, hb]
  have hs : (∑ i, (2 * A i + 2 * B i)) = 2 * ∑ i, (A i + B i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs, ← mul_assoc, mul_comm L 2]
  exact sum_indexForm_endpointWeights g γ hγ e he hL hp hON hvel

end DifferentialGeometry.Geometry.Riemannian.Variation
